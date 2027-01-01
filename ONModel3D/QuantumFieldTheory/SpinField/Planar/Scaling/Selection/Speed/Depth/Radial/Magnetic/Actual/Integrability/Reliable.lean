module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Center

/-! At the center the time weight is one. The common loss for
all orders up to a fixed degree is independent of the precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Finset Reference
open Meet.Green (discount discount_pos)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {N R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {V W : Rows A X S}

variable {z : ℕ → Letters A} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}

def Reliable (l : Filter ℕ) (z : ℕ → Letters A) (G : ∀ s, ℕ → X → Reverse.Row A (S s)) : Prop :=
  ∀ n, ∃ u : ℕ, ∀ t : ℕ, ∃ k d : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    Fine (z s) k d t u C (G s n x)

theorem reliable {F : Jet.Laws A X S}
    (h : ∀ n, Strong l R (fun s => 2*R s+1) q (fun s x i => F s x n i))
    (hz : ∀ᶠ s in l, q s (R s) = z s) :
    Reliable l z (Jet.row R F) := by
  intro n
  obtain ⟨u,h⟩ := h n
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,d,_,h⟩ := h t
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨k,d,C,hC.le,?_⟩
  filter_upwards [h,hz] with s h hs x hx
  simpa only [Jet.row,hs,sub_self,discount,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,
    mul_one] using! h x hx (R s) (by omega)

theorem Reliable.uniform (h : Reliable l z G) (n : ℕ) :
    ∃ u : ℕ, ∀ t : ℕ, ∀ j ≤ n, ∃ k d : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Fine (z s) k d t u C (G s j x) := by
  choose u hu using h
  refine ⟨(range (n+1)).sup u,fun t j hj => ?_⟩
  obtain ⟨k,d,C,hC,hg⟩ := hu j t
  refine ⟨k,d,C,hC,?_⟩
  filter_upwards [hg] with s hs x hx
  exact (hs x hx).mono hC le_rfl le_rfl (le_sup (f := u) (mem_range.mpr (Nat.lt_succ_of_le hj))) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
