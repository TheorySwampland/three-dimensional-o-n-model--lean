module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Opposite
import Mathlib.Tactic.FinCases

/-! Place the square in the original coordinates on the top face
of the cube. Its two transverse coordinates are exchanged by the
turn. The integer cutoff is one step above the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm)
open NonGaussian (betaChi)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Plane (Realization Transports)
open Recovery.Strong.Mesh (field)
open Collar (Sample Reads Near Forecast score table)
open scoped Topology BoundedContinuousFunction

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t c : ℝ} {b : ℕ → ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ι} {j : ι → ℕ}
    {D : ℕ → Set Site} {R : ι → Set Site} {τ : Field 2 ≃ᵐ Field 2}
    {F : Field 2 →ᵇ ℝ}
open Selection.Network.Eliminate.Origin.Outside (turn_apply)
open Equator.Loop.Time.Lower.Contact (squareUnion openSquare)
open Recovery.Plane.Contact (collarInner collarOuter planePosition)
open Metric (closedBall ball)

variable {w s : ℝ} {x : Site} {n : ℕ}

def level (t : ℝ) (u : ℕ → ℕ) (n : ℕ) := height t (u n)

def center (t : ℝ) : Point 2 := Pi.single 2 t

def point (h : Realizes ν S p u Q) (n : ℕ) (x : Site) : ℂ :=
  ⟨location (Window.mesh h n) x 1,location (Window.mesh h n) x 0⟩

def face (h : Realizes ν S p u Q) (t w s : ℝ) :=
  patch (level t u) (sites h (sectionAt w s 0))

def ring (h : Realizes ν S p u Q) (t w s : ℝ) :=
  patch (level t u) (sites h (sectionAt w s 2))

def hole (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) := face h t w s n \ ring h t w s n

theorem level_limit (h : Realizes ν S p u Q) (ht : 0 < t) :
    Tendsto (fun n => (Window.mesh h n).val * (level t u n : ℝ)) atTop (𝓝 t) := by
  have hr := (tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop)
  have ha : Tendsto (fun n => (Window.mesh h n).val) atTop (𝓝 0) :=
    vanishing_reciprocal h.strict h.pos
  have hh := hr.add ha
  rw [add_zero] at hh
  refine hh.congr fun n => ?_
  change (⌊t * (u n : ℝ)⌋₊ : ℝ) / u n + (u n : ℝ)⁻¹ =
    (u n : ℝ)⁻¹ * (↑(⌊t * (u n : ℝ)⌋₊ + 1) : ℝ)
  rw [div_eq_inv_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

theorem mem_patch {A : Set ℂ} :
    x ∈ patch b (sites h A) n ↔ x 2 = (b n : ℤ) ∧ point h n x ∈ A := by
  constructor
  · rintro ⟨z,hz,he⟩
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    have h₂ := congrFun he 2
    change (0:ℤ) = b n-x 2 at h₀
    change z 0 = x 1 at h₁
    change z 1 = x 0 at h₂
    have hc : point h n x = planePosition (Window.mesh h n) z := by
      simp only [point,location,planePosition,h₁,h₂]
    exact ⟨by omega,by rw [hc]; exact hz⟩
  rintro ⟨hx,hy⟩
  refine ⟨![x 1,x 0],hy,?_⟩
  funext i
  fin_cases i <;> simp [Equator.Plane.place,turn_apply,hx]

theorem mem_face :
    x ∈ face h t w s n ↔ x 2 = (level t u n : ℤ) ∧
      |location (Window.mesh h n) x 0| < outsideRadius w s ∧
      |location (Window.mesh h n) x 1| < outsideRadius w s := by
  rw [face,mem_patch]
  change (_ ∧ point h n x ∈ collarOuter {0} w s) ↔ _
  simp [point,collarOuter,squareUnion,openSquare,outsideRadius,and_comm]

theorem mem_ring :
    x ∈ ring h t w s n ↔ x ∈ face h t w s n ∧ point h n x ∉ collarInner {0} w s := by
  rw [ring,face,mem_patch,mem_patch]
  change (_ ∧ point h n x ∈ collarOuter {0} w s \ collarInner {0} w s) ↔ _
  simp only [Set.mem_sdiff,and_assoc]
  rfl

theorem ring_subset (h : Realizes ν S p u Q) (t w s : ℝ) (n : ℕ) :
    ring h t w s n ⊆ face h t w s n := fun _ hx => (mem_ring.mp hx).1

theorem mem_hole :
    x ∈ hole h t w s n ↔ x ∈ face h t w s n ∧ point h n x ∈ collarInner {0} w s := by
  rw [hole,Set.mem_sdiff,mem_ring]
  tauto

theorem face_small (h : Realizes ν S p u Q) (ht : 0 < t) (hw : 0 < w)
    (hs : outsideRadius w s < 3*w) :
    ∀ᶠ n in atTop, face h t w s n ⊆ table h (closedBall (center t) (3*w)) n := by
  filter_upwards [Metric.tendsto_nhds.mp (level_limit h ht) w hw] with n hn x hx
  obtain ⟨h₀,h₁,h₂⟩ := mem_face.mp hx
  change location (Window.mesh h n) x ∈ closedBall (center t) (3*w)
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  have he : location (Window.mesh h n) x 2 = (Window.mesh h n).val * (level t u n : ℝ) := by
    simp [location,h₀]
  rw [Real.dist_eq] at hn
  intro i
  fin_cases i
  · simpa [center] using (h₁.trans hs).le
  · simpa [center] using (h₂.trans hs).le
  simpa [center,he] using (hn.trans_le (by linarith : w ≤ 3*w)).le

theorem band (hw : 0 < w) (ht : 16*w < t) :
    ∀ x ∈ ball (center t) (4*w), t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t := by
  have ht' : 0 < t := by linarith
  intro x hx
  have hc : ‖center t‖ = t := by rw [center,Pi.norm_single,Real.norm_of_nonneg ht'.le]
  have h := abs_lt.mp ((abs_norm_sub_norm_le x (center t)).trans_lt
    (show ‖x-center t‖ < 4*w by rwa [← dist_eq_norm]))
  constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
