module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Minimum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Simple

/-! Compare two laws after a linear change of windows. The change
only has to preserve positivity and pair prices on the test region.
This covers ordinary comparison and the Kelvin transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

structure Match (μ η : FieldLaw 2) (D : Set (Point 2)) (T : RealTest →ₗ[ℝ] RealTest)
    (Δ : ℝ) : Prop where
  left : RegularLaw μ
  right : RegularLaw η
  unit : UnitCovariance μ Δ
  lower : 0 < Δ
  upper : Δ < 3/2
  square : SquareZero μ
  maps : ∀ {f : RealTest}, Inside D f → Window (T f)
  prices : ∀ {f g : RealTest}, Inside D f → Inside D g →
    Pencil.price μ f g = Pencil.price η (T f) (T g)

def Common (μ η : FieldLaw 2) (D : Set (Point 2)) (T : RealTest →ₗ[ℝ] RealTest)
    (A : Source) (ε : ℝ) : Prop :=
  ∀ B ∈ patch D A ε, first μ B = first η (T ∘ B)

def OpenAt (μ : FieldLaw 2) (D : Set (Point 2)) (A : Source) (ε : ℝ)
    (x : Point 2) : Prop :=
  ∃ B ∈ patch D A ε, 0 < first μ B ∧ Visible μ B x

def cross (a b j k : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), (b i * j (n-i) - a i * k (n-i))

def discrepancy (μ η : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) (A : Source)
    (n : ℕ) (f : RealTest) : ℂ :=
  cross (coefficient μ A) (coefficient η (T ∘ A)) (fun i => coeff μ A f i 1)
    (fun i => coeff η (T ∘ A) (T f) i 1) n

variable {μ η : FieldLaw 2} {D : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}
    {Δ : ℝ} {A B : Source} {ε : ℝ}

theorem Match.valid (h : Match μ η D T Δ) (ha : SupportedIn D A) : Valid (T ∘ A) :=
  fun i => h.maps (ha.inside i)

theorem map_source (T : RealTest →ₗ[ℝ] RealTest) (A B : Source) (t : ℝ) :
    T ∘ (A + t • B) = T ∘ A + t • (T ∘ B) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]

theorem Common.vary_eq (he : Common μ η D T A ε) (hb : B ∈ patch D A ε)
    {f : RealTest} (hf : Inside D f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), first μ (vary B f t) = first η (vary (T ∘ B) (T f) t) := by
  filter_upwards [patch_vary hb hf] with t ht
  rw [he _ ht, vary, map_source, show T ∘ bump f = bump (T f) by
    funext i; fin_cases i <;> simp [bump]]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
end
