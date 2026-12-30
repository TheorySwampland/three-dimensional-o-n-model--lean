module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Apply the pinning comparison on two disjoint pieces of a free
volume, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Density

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Density

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed (Observable exterior observe_dependsOn)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)

variable {V W Λ : Finset Site} {D T : Bool → Finset Site} {B : ℝ}

private theorem integral_extension (σ τ : SpinConfiguration 2)
    (F : C(SpinConfiguration 2, ℝ)) (hd : DependsOn F (Λ : Set Site)) :
    (∫ ω, F ω ∂(volumeLaw β Λ 0 σ).toMeasure) =
      ∫ ω, F ω ∂(volumeLaw β Λ 0 τ).toMeasure := by
  rw [integral_volumeLaw, integral_volumeLaw]
  apply congrArg (finiteExpectation (N := 2) β Λ 0)
  funext η
  apply hd
  intro x hx
  simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx)]

variable [Coupling β] in
private theorem pair_integral (o : ↥Λ) (hf : WallGate.Family Λ D (swap V W) T)
    (hc : ∀ k, WallGate.Cost β (D k) (swap V W k) (T k) (Real.exp B))
    (F : C(Pattern 2 V, ℝ)) (G : C(Pattern 2 W, ℝ))
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y) :
    (∫ ω, observe F ω * observe G ω ∂(volumeLaw β Λ 0 (Stress.Fixed.exterior 0)).toMeasure) ≤
      Real.exp (2 * B) *
      (∫ ω, observe F ω ∂(volumeLaw β (D false) 0 (Stress.Fixed.exterior 0)).toMeasure) *
        ∫ ω, observe G ω ∂(volumeLaw β (D true) 0 (Stress.Fixed.exterior 0)).toMeasure := by
  let X : Bool → Stress.Fixed.Observable := fun k => if k then observe G else observe F
  have hx (k : Bool) : Continuous (X k) := by
    cases k
    · exact (observe F).continuous
    · exact (observe G).continuous
  have hp (k : Bool) (ω) : 0 ≤ X k ω := by
    cases k
    · exact hF _
    · exact hG _
  have hd (k : Bool) : DependsOn (X k) (swap V W k : Set Site) := by
    cases k
    · exact Stress.Fixed.observe_dependsOn F
    · exact Stress.Fixed.observe_dependsOn G
  have he := hf.estimate (coupling_pos β).le o (fun _ => Real.exp_pos B) hc hx hp hd
  simp only [Fintype.prod_bool, X, Bool.false_eq_true, ↓reduceIte,
    mul_comm (observe G _) (observe F _)] at he
  rw [two_mul, Real.exp_add, mul_assoc (Real.exp B * Real.exp B),
    mul_comm (∫ ω, observe F ω ∂(volumeLaw β (D false) 0 (Stress.Fixed.exterior 0)).toMeasure)]
  exact he

variable [Coupling β] in
theorem pair_split (σ : SpinConfiguration 2) (hi : neighborhood (V ∪ W) ⊆ Λ)
    (hf : WallGate.Family Λ D (swap V W) T) (hB : 0 ≤ B)
    (hc : ∀ k, WallGate.Cost β (D k) (swap V W k) (T k) (Real.exp B)) :
    Nonempty (Split β (volumeLaw β Λ 0 σ) V W (2 * B)) := by
  have hd : Disjoint V W := (hf.separated Bool.false_ne_true).mono
    (hf.observed false) (hf.observed true)
  have hu := in_region (β := β) σ hi
  by_cases hΛ : Λ.Nonempty
  · obtain ⟨x, hx⟩ := hΛ
    have hs (k : Bool) :=
      (in_region (β := β) (Stress.Fixed.exterior 0) (side_interior hi hf k) _ (Subset.refl _)).window
    refine of_laws hd (hu _ (Subset.refl _)).window (hs false) (hs true) ?_
    intro F G hF hG
    have ha : V ∪ W ⊆ Λ := (subset_neighborhood _).trans hi
    have hl : DependsOn (observe F * observe G) (Λ : Set Site) := by
      intro ω τ he
      exact congrArg₂ (· * ·) (Stress.Fixed.observe_dependsOn F fun x hv => he x (ha (mem_union_left _ hv)))
        (Stress.Fixed.observe_dependsOn G fun x hw => he x (ha (mem_union_right _ hw)))
    exact (integral_extension (β := β) σ (Stress.Fixed.exterior 0) (observe F * observe G) hl).trans_le
      (pair_integral ⟨x, hx⟩ hf hc F G hF hG)
  · have he : Λ = ∅ := not_nonempty_iff_eq_empty.mp hΛ
    have hj : neighborhood W ⊆ W ∪ ∅ :=
      ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors subset_union_right).trans hi).trans (by rw [he]; exact empty_subset _)
    obtain ⟨s⟩ := energy hu hd hj
    exact ⟨s.raise (by simpa using mul_nonneg zero_le_two hB)⟩

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction WallGate Angle
open Mesh.Root.Block (mem_move_box)
open scoped Classical

variable {V W Λ A : Finset Site} {h : ℝ} {r : ℕ} {c : Site}

private theorem small (hw : W ⊆ move c (box (4 * r))) {x : Site} (hx : x ∈ W) :
    ‖x - c‖ ≤ 4 * (r : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Mesh.Root.Block.mem_move_box c x (4*r)).mp (hw hx)

private theorem bounded_seam (hw : W ⊆ move c (box (4 * r))) (hu : h ≤ 1)
    (hl : 15 ≤ h * (r : ℝ)) {x : Site} (hx : x ∈ Collar.seam W (h * r / 2) A) :
    ‖x - c‖ ≤ 5 * (r : ℝ) := by
  obtain ⟨w,hw',hclose⟩ := (mem_filter.mp hx).2.1
  have hr := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  linarith only [hr,hl,hclose,small hw hw',norm_sub_le_norm_sub_add_norm_sub x w c]

private theorem scaled (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (h : ℝ), 0 < h → h ≤ 1 → 15 ≤ h * (r : ℝ) →
      ∀ (c : Site) (D S T : Finset Site), (∀ x ∈ S, ‖x - c‖ ≤ 5 * (r : ℝ)) →
        (∀ x ∈ S, ∀ y ∈ T, h * r / 2 - 1 ≤ ‖y - x‖) →
          WallGate.Angle.UniformCross D S T (C * (1/h)^3) := by
  obtain ⟨C,hC,hp⟩ := WallGate.Angle.uniformCross_polynomial ht
  refine ⟨303^3 * C,by positivity,?_⟩
  intro r h hh hu hl c D S T hS hT
  have eq : 15 / h * (h * r / 3) = 5 * (r : ℝ) := by field_simp; ring
  apply WallGate.Angle.UniformCross.mono (hp (15 / h) (by positivity) (h * r / 3) (by linarith only [hl])
    c D S T (by rw [eq]; exact hS) (fun x hx y hy =>
      le_trans (by linarith only [hl] : h * r / 3 ≤ h * r / 2 - 1) (hT x hx y hy)))
  have hg : (20 : ℝ) * (15 / h) + 3 ≤ 303 * (1 / h) := by
    field_simp
    linarith only [hu]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 3) hC.le).trans_eq ?_
  rw [mul_pow]
  ring

/-- A single inverse-cubic budget independent of the temperature, the volume,
the exterior configuration, the translation, and the two records. -/
theorem finite_far (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) [Coupling β] (r : ℕ) (c : Site) (V W Λ : Finset Site) (σ : SpinConfiguration 2)
      (h : ℝ), 0 < h → h ≤ 1 → 15 ≤ h * (r : ℝ) →
      W ⊆ move c (box (4*r)) → (∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) →
      neighborhood (V ∪ W) ⊆ Λ →
      Nonempty (Split β (volumeLaw β Λ 0 σ) V W (C * (1/h)^3)) := by
  obtain ⟨C,hC,hp⟩ := scaled ht
  refine ⟨4 * C,by positivity,?_⟩
  intro β _ r c V W Λ σ h hh hu hl hw hv hi
  let s := h * r / 2
  have hgap : ∀ w ∈ W, ∀ v ∈ V, 2 * s ≤ ‖w - v‖ := by
    intro w hw' v hv'
    dsimp only [s]
    linarith only [hv w hw' v hv']
  have hf := Collar.family (by dsimp [s]; linarith only [hl] : 1 < s)
    ((subset_neighborhood _).trans hi) hgap
  rw [show 4 * C * (1 / h)^3 = 2 * (2 * (C * (1 / h)^3)) by ring]
  refine pair_split σ hi hf (by positivity) fun k =>
    WallGate.Angle.UniformCross.cost_le ?_ (hf.disjoint k) (coupling_pos β).le (coupling_le β)
  cases k
  · apply WallGate.Angle.uniformCross_swap
    apply hp r h hh hu hl c
    · exact fun _ hx => bounded_seam hw hu hl hx
    intro x hx y hy
    rw [norm_sub_rev]
    exact Collar.away hgap false hy hx
  · apply hp r h hh hu hl c
    · intro x hx
      exact (small hw hx).trans (by linarith only [Nat.cast_nonneg (α := ℝ) r])
    exact fun _ hx _ hy => Collar.away hgap true hx hy

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Density
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Centered

section

variable {β : ℝ}

open MeasureTheory Finset White Buffer

variable (β) in
def logDensity (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset Tag) (p : Sample) : ℝ :=
  Real.log (White.density β ν X U J D p)

variable (β) in
def middle (ν : Channel.State) (X : ℝ) (U V W : Finset Site)
    (Y : Panel) (l : ℝ) (p : Sample) : ℝ :=
  logDensity β ν X U (V ∪ W) (Bridge.tags Y) p -
    logDensity β ν X U (V ∪ W) (Bridge.tags (part Y (side W Y.support l))) p

variable (β) in
def increment (ν : Channel.State) (X : ℝ) (U J P W : Finset Site)
    (Y : Panel) (p : Sample) : ℝ :=
  let f := fun A => logDensity β ν X U A (Bridge.tags Y) p
  f (J ∪ P ∪ W) + f J - f (J ∪ P) - f (J ∪ W)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered
end
