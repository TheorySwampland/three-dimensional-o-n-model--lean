module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Observation

/-! Uniform boundedness of the local columns removes the varying
Kelvin weight. The result now tests against the same magnetic word
at every parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Reference
open Letter.Packet.Field (mean mean_measurable abs_mean_le)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (Approaches step)
open scoped BoundedContinuousFunction

variable {A : Type} [Fintype A] {m n : ℕ} {L : Channel (width m) A}
    {U W : Reader A} {V : I → Reader A} {P : I → FieldLaw 2}
    {G : I → Reference.Source}

open Stress.Shear.Net.Window (radial radial_eq interior_of_valid)
open Stress.Shear.Net.Law (product_ae)
open Letter.Packet.Field.Annulus (Local)
open Spherical.Heat (vector represents)
variable {r : Spacing} {G₀ : Reference.Source} {X : Field 2 → ℝ}

def SmoothLimit (l : Filter I) (X : ∀ i, Hall (k i) (δ i)) (X₀ : Hall K Δ) : Prop :=
  ∀ w : Word, Tendsto (fun i => ⟪X i,w.vector (magneticExtension (k i)) (δ i)⟫) l
    (𝓝 ⟪X₀,w.vector (magneticExtension K) Δ⟫)

theorem Tests.words (t : Tests l P V Q W) (hd : Tendsto δ l (𝓝 Δ)) (hb : CompactBound l k δ)
    (s : Data Q K Δ) (hg : Reference.Generates G₀ Q)
    (si : ∀ i, Data (P i) (k i) (δ i)) (hi : ∀ i, Reference.Generates (G i) (P i))
    {g : I → Recovery.Letter.Word A n → ℝ} {f : Recovery.Letter.Word A n → ℝ}
    (hf : Tendsto g l (𝓝 f)) (hx : Local r (mean W n f))
    (hy : ∀ i, Local r (mean (V i) n (g i)))
    (hn : ∀ᶠ i in l, ‖Spherical.Heat.read (si i) (hi i) (hy i)‖ ≤ C) :
    SmoothLimit l (fun i => Spherical.Heat.read (si i) (hi i) (hy i))
      (Spherical.Heat.read s hg hx) := by
  intro w
  have h₀ := t.adjusted_pair hd s hg si hi hf hx hy w
  have h₁ := (window_limit (.of_forall si) hb hd w).const_mul C
  rw [mul_zero] at h₁
  refine h₀.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₁)
  filter_upwards [hn] with i hC
  rw [dist_eq_norm,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

open Spherical (smooth Polynomial)

theorem SmoothLimit.smooth {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}
    (h : SmoothLimit l v v₀) (a : Spherical.Polynomial) :
    Tendsto (fun i => ⟪v i,Spherical.smooth (k i) (δ i) a⟫) l
      (𝓝 ⟪v₀,Spherical.smooth K Δ a⟫) := by
  simp only [Spherical.smooth,Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,
    real_inner_smul_right]
  exact tendsto_finsetSum _ fun w _ => (h w).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
