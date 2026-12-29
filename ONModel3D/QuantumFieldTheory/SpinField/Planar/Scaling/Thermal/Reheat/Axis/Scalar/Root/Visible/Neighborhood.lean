module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Front
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
import Mathlib.Tactic.Ring

/-! On a neighborhood of any strictly ordered time tuple, one
fixed magnetic probe approximates the weighted cell observation.
Both the support and the error bound hold uniformly in the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Stress.Multiple.Expansion.Window (Block)

variable {A : Block} {u : Spacing} {ε : ℝ}

def integrand (u a z : Spacing) (A : Block) (x : Config 2 A.n) (σ : Ω) :=
  (Real.sqrt 2 * (gain u z).val)^A.n *
    Integral.tensor (lens a) A.l A.f (shift (origin a) σ) x

def scalar (u : Spacing) (A : Block) (x : Config 2 A.n) :=
  (Real.sqrt 2 * u.val)^A.n * ∏ i, A.f i (x i)

theorem scalar_continuous (u : Spacing) (A : Block) : Continuous (scalar u A) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ => (A.f i).continuous.comp (continuous_apply i))

theorem integrand_eq (u a z : Spacing) (A : Block) (x : Config 2 A.n) :
    integrand u a z A x =
      scalar u A (Collision.rounded (lens a) ∘ x) • draw z A.l (front a x) := by
  funext σ
  have he (w : Site) : σ (θ (θ w)) = σ w := congrFun (Plate.Lattice.reflect_involutive σ) w
  simp only [integrand,Integral.tensor,Integral.leg,Finset.prod_mul_distrib,
    gain,scalar,Pi.smul_apply,smul_eq_mul,draw,front,Function.comp_apply,he,shift]
  rw [← mul_assoc (Real.sqrt 2) u.val,mul_pow _ z.val]
  ring

theorem near (h : Realization S b a z Q) (hS : IsRawField S) (u : Spacing)
    (A : Block) {x : Config 2 A.n} (hp : Rotation.Positive 0 (image x)) (hε : 0 < ε) :
    ∃ (p : Probe →₀ ℝ) (U : Set (Config 2 A.n)), IsOpen U ∧ x ∈ U ∧ ∀ᶠ k in atTop,
      ∀ y ∈ U, negative (integrand u (a k) (z k) A y) ∧
      square (b k) (integrand u (a k) (z k) A y - polynomial (a k) (z k) p) ≤ ε^2 := by
  let P : Probe := ⟨A.n,A.l,image x,hp⟩
  let p := Finsupp.single P (scalar u A x)
  have ht : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 x,
      negative (integrand u (a q.1) (z q.1) A q.2) ∧
      square (b q.1) (integrand u (a q.1) (z q.1) A q.2 - polynomial (a q.1) (z q.1) p)
        ≤ ε^2 := by
    rw [eventually_iff_seq_eventually]
    intro q hq
    let k := fun i => (q i).1
    let y := fun i => (q i).2
    have hk : Tendsto k atTop atTop := tendsto_fst.comp hq
    have hy : Tendsto y atTop (𝓝 x) := tendsto_snd.comp hq
    have hw := Infrared.Transit.Grid.subsequence h hk
    let r (i : ℕ) := scalar u A (Collision.rounded (lens (a (k i))) ∘ y i)
    have hr : Tendsto r atTop (𝓝 (scalar u A x)) :=
      ((scalar_continuous u A).tendsto x).comp
        (Equator.Magnetic.rounded_limit (lens_vanishing hw.fine) hy)
    have hg := draw_limit hw hS P (x := fun i => front (a (k i)) (y i))
      (front_limit hw.fine hy) hr
    filter_upwards [front_correct hw.fine hy hp,hg.eventually_le_const (sq_pos_of_pos hε)]
      with i hi hi'
    rw [integrand_eq]
    exact ⟨draw_negative _ _ hi _,hi'⟩
  obtain ⟨_,hk,_,hy,he⟩ := eventually_prod_iff.mp ht
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hy
  exact ⟨p,U,ho,hx,hk.mono fun _ h _ h' => he h (hu h')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
