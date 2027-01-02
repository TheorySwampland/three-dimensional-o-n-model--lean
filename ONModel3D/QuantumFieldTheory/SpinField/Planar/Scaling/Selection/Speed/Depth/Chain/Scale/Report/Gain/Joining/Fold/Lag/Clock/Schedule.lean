module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Range

/-! Choose a finite set of offsets after proving their signs. A common physical step larger than the doorway diameter also handles the zero-mark Gram words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Network Reconcile

variable {κ : Type} {F : Flow.Frame κ}

abbrev Pair (F : Flow.Frame κ) := Fin F.ends.count × Fin F.ends.count

structure Schedule (F : Flow.Frame κ) where
  cap : ℕ
  tick : Pair F → ℕ → Fin (cap+1)
  time : ∀ q n, ((tick q n).val : ℤ) = ((n*F.long : ℕ) : ℤ) - clock F q.1 q.2 n

theorem schedule (h : Flow.Fit F) (hp : 8 < F.period) : Nonempty (Schedule F) := by
  obtain ⟨C,hC⟩ := lag_bound h
  let t := fun (q : Pair F) (n : ℕ) => ((n*F.long : ℕ) : ℤ) - clock F q.1 q.2 n
  have he (q : Pair F) (n : ℕ) : (t q n).natAbs ≤ C := by
    cases n with
    | zero => simpa only [t,Nat.zero_mul,Nat.cast_zero,zero_sub,Int.natAbs_neg] using
        (hC q.1 q.2 0).2.1
    | succ n => exact (hC q.1 q.2 n).1
  refine ⟨⟨C,fun q n => ⟨(t q n).natAbs,Nat.lt_succ_of_le (he q n)⟩,?_⟩⟩
  intro q n
  change ((t q n).natAbs : ℤ) = t q n
  have hzero : 0 ≤ t q n := sub_nonneg.mpr (clock_le q.1 q.2 h hp n)
  omega

namespace Schedule

variable (T : Schedule F)

theorem bridge_time (q : Pair F) (l : ℕ) :
    -(((T.tick q (l+1)).val : ℕ) : ℤ) = -bridgeLag F q.1 q.2 l :=
  congrArg Neg.neg (T.time _ _)

theorem gram_time (q : Pair F) (l : ℕ) :
    -((((l+1)*F.long+(T.tick q 0).val:ℕ):ℤ)) = -gramLag F q.1 q.2 l := by
  rw [Nat.cast_add,T.time,Nat.zero_mul,Nat.cast_zero,zero_sub,gramLag,sub_eq_add_neg]

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
