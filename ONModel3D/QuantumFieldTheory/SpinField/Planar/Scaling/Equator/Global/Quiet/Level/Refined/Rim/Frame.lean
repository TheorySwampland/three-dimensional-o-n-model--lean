module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Power

/-! The frame at a point of a circular seam. Only bounded windows
enter its algebra, even on the unbounded side of the circle. -/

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

def Small (G : Ground H) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ p b : ℂ, ∀ R r t : ℝ, dist p b = R →
    0 < r → r ≤ R → 0 < t → t < ε*r → ∀ N : Set ℂ,
    N = ball b R ∨ N = (closedBall b R)ᶜ →
      frameCharge G.vacuum (planeNet G.net) (N \ closedBall p t) (ball p r) (N ∩ ball p t) ≤
        ENNReal.ofReal (C * (t/r)^((1:ℝ)/2))

def base (c : ℂ) (t : ℝ) := above c.im \ closedBall c t
def probe (c : ℂ) (t : ℝ) := above c.im ∩ ball c t
def region (c : ℂ) (r t : ℝ) := base c t ∩ ball c r

theorem above_open (r : ℝ) : IsOpen (above r) := isOpen_lt continuous_const Complex.continuous_im
theorem below_open (r : ℝ) : IsOpen (below r) := isOpen_lt Complex.continuous_im continuous_const
theorem base_open (c : ℂ) (t : ℝ) : IsOpen (base c t) := (above_open _).sdiff isClosed_closedBall
theorem probe_open (c : ℂ) (t : ℝ) : IsOpen (probe c t) := (above_open _).inter isOpen_ball

theorem transform {f : ℂ → ℂ} (h : PlanarMap Ω M M f) (hΩ : ‖Ω‖ = 1)
    (hx : IsOpen X) (hf : IsOpen F) (hb : Bornology.IsBounded F)
    (hy : IsOpen Y) (ht : Bornology.IsBounded Y) :
    frameCharge Ω M X F Y = frameCharge Ω M (f ⁻¹' X) (f ⁻¹' F) (f ⁻¹' Y) := by
  obtain ⟨u,hu,hm⟩ := h
  rw [frameCharge,frameCharge,← preimage_inter,hm _ (hx.inter hf) (hb.subset inter_subset_right),
    hm F hf hb,hm Y hy ht,conjugate_commutant,← conjugate_join]
  symm
  simpa only [hu] using chargeAt_conjugate u hΩ (M (X ∩ F))
    (join (M (X ∩ F)) (M F).commutant) (M Y)

theorem translate (h : PlanarRigid Ω M) (c : ℂ) :
    PlanarMap Ω M M (fun z => z+c) := by
  simpa only [rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add] using h 1 (-c)

theorem centered (h : PlanarRigid Ω M) (hΩ : ‖Ω‖ = 1) (c : ℂ) (r t : ℝ) :
    frameCharge Ω M (base c t) (ball c r) (probe c t) =
      frameCharge Ω M (base 0 t) (ball 0 r) (probe 0 t) ∧
    frameCharge Ω M (below c.im) (ball c r) (probe c t) =
      frameCharge Ω M (below 0) (ball 0 r) (probe 0 t) := by
  have ha : (fun z => z+c) ⁻¹' base c t = base 0 t := by
    ext z
    simp [base,above,dist_eq_norm]
  have hp : (fun z => z+c) ⁻¹' probe c t = probe 0 t := by
    ext z
    simp [probe,above,dist_eq_norm]
  have he : (fun z => z+c) ⁻¹' below c.im = below 0 := by
    ext z
    simp [below]
  have hf : (fun z => z+c) ⁻¹' ball c r = ball 0 r := by
    ext z
    simp [dist_eq_norm]
  have hw {A : Set ℂ} (ho : IsOpen A) := transform (Y := probe c t) (F := ball c r)
    (translate h c) hΩ ho isOpen_ball isBounded_ball (probe_open _ _)
    (isBounded_ball.subset inter_subset_right)
  rw [hw (base_open _ _),hw (below_open _),ha,hp,he,hf]
  exact ⟨rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
