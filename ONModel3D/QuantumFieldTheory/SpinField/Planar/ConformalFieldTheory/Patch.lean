module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Exponent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! A local inversion test on a single competing law using
shrinking windows at distinct points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision Scaling.FirstZero.Ball
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Scaling.FirstZero
open UniqueCFT.Kelvin (positions inv_bijective)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {μ η : FieldLaw 2} {δ Δ : ℝ} {z : UnitFn}
    {K : Kernel 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Read a word on shrinking probability windows, with one component at each point. -/
def sample (μ : FieldLaw 2) {n : ℕ} (l : Fin n → Fin 2) (x : Config 2 n) (j : ℕ) : ℝ :=
  RealWord μ l fun i => Split.bump (x i) j

theorem sample_limit (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    Tendsto (sample μ l x) atTop (𝓝 (K n l x)) :=
  word_limit hm hk l hx Rotation.radius_tendsto (fun j i => Split.bump_at (x i) j)

/-- The two tested configurations stay off the diagonals. Only one
nonempty open patch of initial configurations is used. -/
def Patch (η : FieldLaw 2) (δ : ℝ) : Prop :=
  ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
    ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x → (∀ i, x i ∈ V) →
      Tendsto (fun j => sample η l x j - Ball.weight (-δ) x * sample η l (positions x) j)
        atTop (𝓝 0)

theorem Patch.of_conformal (hm : RepresentsMoments η M) (hk : RepresentsSeparated M K)
    (h : Conformal K δ) : Patch η δ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Point 2)
  refine ⟨{0}ᶜ, isClosed_singleton.isOpen_compl, ⟨y, hy⟩, fun h => h rfl, ?_⟩
  intro n l x hx hz
  have hi : Function.Injective (positions x) := inv_bijective.1.comp hx
  have he : K n l (positions x) = Ball.weight δ x * K n l x := (h n l x hx).2 hz
  have ht := (sample_limit hm hk l hx).sub ((sample_limit hm hk l hi).const_mul (Ball.weight (-δ) x))
  rw [he, ← mul_assoc, weight_cancel δ (x := x) hz, one_mul, sub_self] at ht
  exact ht

theorem Patch.multiple (h : Patch η δ) (hm : IsPositiveMultiple μ η) : Patch μ δ := by
  obtain ⟨c, rfl⟩ := hm
  obtain ⟨V, ho, hn, hz, hv⟩ := h
  refine ⟨V, ho, hn, hz, fun n l x hx hV => ?_⟩
  have ht := (hv n l x hx hV).const_mul (c.val ^ n)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp only [sample, RealWord, mixedMoment_map_smul, mul_sub, mul_left_comm (c.val ^ n) (Ball.weight _ _)]

theorem Patch.conformal (h : Patch μ Δ) (hr : Reconstructs μ M W)
    (hk : RepresentsSeparated M K) (ha : Analytic K) (hs : Scales μ Δ) :
    Conformal K Δ := by
  obtain ⟨V, ho, hn, hz, hv⟩ := h
  refine continue_pull ha ho hn hz ?_ (similar hr hk hs)
  intro n l x hx hV
  have hi : Function.Injective (positions x) := inv_bijective.1.comp hx
  have ht := (sample_limit hr.1 hk l hx).sub
    ((sample_limit hr.1 hk l hi).const_mul (Ball.weight (-Δ) x))
  exact sub_eq_zero.mp (tendsto_nhds_unique ht (hv n l x hx hV))

/-- Existence only along a single, possibly irregular, sequence and in
its own units. There is no assertion about other cluster laws. -/
def HasPatch (ν : State) (S : LatticeFamily) : Prop :=
  ∃ (η : FieldLaw 2) (δ : ℝ), IsCompetingLimit ν S η ∧ Scales η δ ∧ Patch η δ

theorem HasPatch.transfer (h : HasPatch ν S) (hu : Input ν S z μ Δ) : Patch μ Δ := by
  obtain ⟨η, δ, he, hs, hp⟩ := h
  obtain rfl := (unique_exponent hu η he δ).mp hs
  exact hp.multiple (competitors_multiple hu.free hu.raw plateau_ne_zero (full hu)
    μ η (competing hu) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
