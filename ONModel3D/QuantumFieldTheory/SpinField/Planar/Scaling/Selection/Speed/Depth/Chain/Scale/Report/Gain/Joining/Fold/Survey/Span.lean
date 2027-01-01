module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor

/-! Each sequence within the narrow interval leaves arbitrarily large linear margins in the original interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Asymptotics Reference

variable {l L : Filter ℕ} {T T' j : ℕ → ℕ}

theorem Word.Track.Long.short (h : Word.Track.Long l j T) :
    ∀ᶠ s in l, j s ≤ T s := by
  filter_upwards [h 1] with s hs
  omega

theorem Word.Track.long (ho : (fun s => (T' s:ℝ)) =o[l] fun s => (T s:ℝ))
    (hl : L ≤ l) (hj : Tendsto j L atTop) (ht : ∀ᶠ s in L, j s ≤ T' s) :
    Word.Track.Long L j T := by
  intro B
  have hx := (ho.const_mul_left ((B+2:ℕ):ℝ)).bound one_pos
  filter_upwards [hx.filter_mono hl,hj.eventually_ge_atTop 1,ht] with s hs hp hq
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hs
  have h : (B+2)*T' s ≤ T s := by exact_mod_cast hs
  have h₁ := (Nat.mul_le_mul_left (B+2) hq).trans h
  rw [add_mul] at h₁
  omega

theorem Word.Track.subspan (hn : ∀ᶠ s in l, T' s ≤ T s) (hl : L ≤ l) :
    (fun s => (T' s:ℝ)) =O[L] fun s => (T s:ℝ) := by
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [hn.filter_mono hl] with s hs
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Nat.cast_le] using hs

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X} {a : ℕ → ℝ}

theorem Word.Survey.Ancestor.narrow (h : Word.Survey.Ancestor l a T z U)
    (hn : ∀ᶠ s in l, T' s ≤ T s) : Word.Survey.Ancestor l a T' z U := by
  intro k B hB
  obtain ⟨C,hC,he⟩ := h k B hB
  refine ⟨C,hC,fun M => ?_⟩
  filter_upwards [he M,hn] with s hs ht i hi h₁ h₂
  exact hs i hi (h₁.trans ht) (h₂.trans ht)

theorem Actual.Integrability.Whole.narrow (h : Actual.Integrability.Whole l a T z U)
    (hn : ∀ᶠ s in l, T' s ≤ T s) : Actual.Integrability.Whole l a T' z U := by
  intro k p B
  obtain ⟨C,hC,he⟩ := h k p B
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hn] with s hs ht i hi h₁ h₂
  exact hs i hi (h₁.trans ht) (h₂.trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
