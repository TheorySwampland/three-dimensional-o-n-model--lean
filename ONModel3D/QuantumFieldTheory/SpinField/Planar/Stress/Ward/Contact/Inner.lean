module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Center

/-! Match the physical inner-ball estimate to the half-separation variable
of the continuum splitting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Fixed.Construction.ContactGrid

variable {n : ℕ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
  {K₀ : Kernel 2} {h : ℝ}

def SmallBall (K₀ : Kernel 2) (Δ B : ℝ) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) : Prop :=
  ∀ d : ℝ, 0 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in (atBot : Filter Spacing),
    ∀ j : ℕ, 2*shellSize j ≤ d*t.val → |Slice.Leg.centerIntegral K₀ Δ B t f A j| < ε

theorem SmallBall.inner (hs : SmallBall K₀ Δ B f A)
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K₀ m a x) : InnerLimit (removed G Δ B f A) := by
  intro d hd ε hε
  have hr : 0 < Real.sqrt 2 := by positivity
  obtain ⟨t₀,ht₀⟩ := eventually_atBot.mp (hs (d * Real.sqrt 2) (by positivity) ε hε)
  have hu := mul_pos t₀.property hr
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)] with h hh ht j hj
  let t : Spacing := ⟨h / Real.sqrt 2, div_pos hh hr⟩
  have he : Real.sqrt 2 * t.val = h := mul_div_cancel₀ _ hr.ne'
  have hle : t ≤ t₀ := (div_le_iff₀ hr).mpr ht.le
  have hb := ht₀ t hle j (by rw [mul_assoc, he]; exact hj)
  have hm : removed G Δ B f A h j = Slice.Leg.centerIntegral K₀ Δ B t f A j := by
    rw [removed, Slice.Leg.centerIntegral, he]
    refine integral_congr_ae ?_
    filter_upwards [splitDensity_ae_magnetic (Δ := Δ) (B := B) hG f A hh] with p hp
    rw [hp]
  rw [hm]
  exact hb

theorem removed_eq_magnetic (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m),
    Function.Injective x → G m (.inl ∘ a) x = K₀ m a x) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (hh : 0 < h) (j : ℕ) :
    removed G Δ B f A h j = removed (magneticExtension K₀) Δ B f A h j := by
  unfold removed
  refine integral_congr_ae ?_
  have hm (m) (l : Fin m → Fin 2) (p : Config 2 m) (_hp : Function.Injective p) :
      magneticExtension K₀ m (.inl ∘ l) p = K₀ m l p :=
    congrFun (magneticExtension_spin K₀ m l) p
  filter_upwards [(splitDensity_ae_magnetic (Δ := Δ) (B := B) hG f A hh).trans
    (splitDensity_ae_magnetic hm f A hh).symm] with p hp
  rw [hp]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
