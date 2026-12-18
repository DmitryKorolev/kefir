//! Charged storage, either the decoder's vector or a frozen prefix.
//! A prefix never owns a capacity and can only be shortened by its reader.
use crate::resource::ResourceError;

pub(crate) enum Column<'a, T> {
    Owned(Vec<T>),
    Prefix(&'a [T]),
}

impl<T> Default for Column<'_, T> {
    fn default() -> Self {
        Self::Owned(Vec::new())
    }
}

impl<T> std::ops::Deref for Column<'_, T> {
    type Target = [T];
    #[inline(always)]
    fn deref(&self) -> &[T] {
        match self {
            Self::Owned(v) => v,
            Self::Prefix(s) => s,
        }
    }
}
impl<T> Column<'_, T> {
    #[inline]
    pub(crate) fn prefix(&self, end: usize) -> Result<Column<'_, T>, ResourceError> {
        Ok(Column::Prefix(
            self.get(..end).ok_or(ResourceError::Invariant)?,
        ))
    }
    #[inline]
    pub(crate) fn owned(&mut self) -> Result<&mut Vec<T>, ResourceError> {
        match self {
            Self::Owned(v) => Ok(v),
            Self::Prefix(_) => Err(ResourceError::Invariant),
        }
    }
    pub(crate) fn capacity(&self) -> usize {
        match self {
            Self::Owned(v) => v.capacity(),
            Self::Prefix(_) => 0,
        }
    }
}
