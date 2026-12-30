module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Fit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalize the original supporting circle at an arbitrary point.
The ratio of the two frame radii is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

open Complex (I)
open Corner.Chart (flatten flatten_apply flatten_twice flatten_pole flatten_disk flatten_height
  open_flatten dist_flatten placePlane placePlane_map)
variable {u : Circle}

def chart (b : ℂ) (R : ℝ) (u : Circle) (z : ℂ) := placePlane R u z + b

theorem choose (hp : dist p b = R) (hr : 0 < R) :
    ∃ u : Circle, chart b R u I = p := by
  let u := (p-b) / ((R:ℂ)*I)
  have hn : ‖u‖ = 1 := by
    rw [show u = (p-b) / ((R:ℂ)*I) from rfl,norm_div,← dist_eq_norm,hp,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.le,div_self hr.ne']
  let v : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr hn⟩
  have h₁ : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (R:ℂ)*(u*I)+b = p := by
    rw [show (R:ℂ)*(u*I) = u*((R:ℂ)*I) by ring]
    unfold u
    rw [div_mul_cancel₀ _ (mul_ne_zero h₁ Complex.I_ne_zero),sub_add_cancel]
  have hf : placePlane R v I+b = p := by
    rw [placePlane,rotation_apply,Complex.real_smul]
    exact he
  exact ⟨v,hf⟩

theorem chart_dist (hr : 0 < R) (u : Circle) (b z p : ℂ) :
    dist (chart b R u z) (chart b R u p) = R * dist z p := by
  rw [chart,chart,dist_add_right,placePlane,placePlane,dist_smul₀,
    Real.norm_of_nonneg hr.le,LinearIsometryEquiv.dist_map]

theorem chart_map (q : Lower.Source G τ V) (hm : Cell.Dilates G)
    (hr : 0 < R) (u : Circle) (b : ℂ) :
    PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (chart b R u) := by
  obtain ⟨U,hU,hu⟩ := translate q.rigid b
  obtain ⟨W,hW,hw⟩ := placePlane_map hr q.rigid (hm R hr) u
  refine ⟨W*U,by simp only [LinearIsometryEquiv.coe_mul,Function.comp_apply,hU,hW],?_⟩
  intro A ho hb
  have hi : Isometry (fun z : ℂ => z+b) := isometry_add_right b
  rw [UniqueCFT.Geometry.Wedge.conjugate_mul,← hu A ho hb,
    ← hw _ (ho.preimage hi.continuous) (hi.antilipschitzWith.isBounded_preimage hb)]
  rfl

theorem chart_ball (hr : 0 < R) (he : chart b R u z = p) (r : ℝ) :
    chart b R u ⁻¹' ball p r = ball z (r/R) := by
  rw [← he]
  ext v
  rw [mem_preimage,mem_ball,chart_dist hr,mem_ball,lt_div_iff₀' hr]

theorem chart_closed (hr : 0 < R) (he : chart b R u z = p) (r : ℝ) :
    chart b R u ⁻¹' closedBall p r = closedBall z (r/R) := by
  rw [← he]
  ext v
  rw [mem_preimage,mem_closedBall,chart_dist hr,mem_closedBall,le_div_iff₀' hr]

theorem chart_side (hr : 0 < R) (u : Circle)
    (h : N = ball b R ∨ N = (closedBall b R)ᶜ) :
    chart b R u ⁻¹' N = ball 0 1 ∨ chart b R u ⁻¹' N = (closedBall 0 1)ᶜ := by
  have hz : chart b R u 0 = b := by simp [chart,placePlane]
  rcases h with rfl|rfl
  · left
    rw [chart_ball hr hz,div_self hr.ne']
  right
  rw [preimage_compl,chart_closed hr hz,div_self hr.ne']

theorem normalize [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hg : Corner.Circles G) (hm : Cell.Dilates G) (hp : dist p b = R)
    (hr : 0 < r) (hR : r ≤ R) (ht : 0 < t) (hd : t/r < 1/1024)
    (h : N = ball b R ∨ N = (closedBall b R)ᶜ) :
    frameCharge G.vacuum (planeNet G.net) (N \ closedBall p t) (ball p r) (N ∩ ball p t) ≤
      Corner.Thin.fee G (1/128) (1/64) (3*(t/r)) := by
  have h₁ := hr.trans_le hR
  obtain ⟨u,hu⟩ := choose hp h₁
  have ho : IsOpen N := h.elim (fun he => he.symm ▸ isOpen_ball)
    (fun he => he.symm ▸ isClosed_closedBall.isOpen_compl)
  have hf := chart_map q hm h₁ u b
  rw [transform hf q.unit (ho.sdiff isClosed_closedBall) isOpen_ball isBounded_ball
    (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right),
    preimage_sdiff,preimage_inter,chart_ball h₁ hu,chart_ball h₁ hu,chart_closed h₁ hu,
    show t/R = r/R*(t/r) by field_simp]
  exact unit_bound q hg hm (div_pos hr h₁) ((div_le_one h₁).mpr hR)
    (div_pos ht hr) hd (chart_side h₁ u h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
