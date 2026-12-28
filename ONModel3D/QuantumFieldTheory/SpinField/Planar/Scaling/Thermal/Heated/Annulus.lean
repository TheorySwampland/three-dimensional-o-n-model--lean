module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Pointwise
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Use the same external magnetic pair for the heat insertion. Its
distance from the full bounded region of the local trial is a fixed
fraction of the outer scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Critical Heat Filter
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)

def margin (N : ℕ) : ℝ := 1 / (4 * ((N:ℝ)+1))

theorem margin_pos (N : ℕ) : 0 < margin N := by unfold margin; positivity

def Far (N : ℕ) (s : ℝ) : Prop := (N:ℝ)+3 ≤ margin N * s

theorem eventually_far (N : ℕ) : ∀ᶠ s : ℝ in atTop, Far N s :=
  (eventually_ge_atTop (((N:ℝ)+3)/margin N)).mono fun _ hs =>
    (div_le_iff₀' (margin_pos N)).mp hs

variable {N : ℕ} {s : ℝ}

theorem Far.positive (h : Far N s) : 0 < s :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : (0:ℝ) < N+3) h) (margin_pos N).le

theorem Far.dist (h : Far N s) {z y : Point 2} (hz : ‖z‖ ≤ N+3)
    (hy : s / (N+1) ≤ radius y) : margin N * s ≤ dist z y := by
  have hm : 4 * (margin N * s) = s / (N+1) := by
    unfold margin
    field_simp
  have hr := Collision.Ring.radius_le_two_norm y
  have hn := norm_le_norm_sub_add y z
  rw [← dist_eq_norm,dist_comm] at hn
  linarith only [hz,show (N:ℝ)+3 ≤ margin N*s from h,hm,hy,hr,hn]

theorem Far.separated (h : Far N s) (x : Table N s) {z : Point 2} (hz : ‖z‖ ≤ N+3) :
    Insertion.separated (margin N) (N+1) s (x.left,x.right) z := by
  have hd := (div_pos h.positive (by positivity : 0 < (N:ℝ)+1)).trans_le x.gap.1
  have he : x.left ≠ x.right := by
    intro e
    rw [e,sub_self] at hd
    simp [radius] at hd
  exact ⟨he,x.gap.2.trans_eq (mul_comm ..),h.dist hz x.first.1,h.dist hz x.second.1⟩

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P} {E : SingleBond}

def Table.sensor (x : Table N s) (he : Insertion h E)
    (hs : Far N s) (z : Point 2) (hz : ‖z‖ ≤ N+3) : Sensor.Observation h :=
  let hd := hs.separated x hz
  ⟨(x.left,x.right),z,hd.1,hd.off hs.positive (margin_pos N)
    (Metric.mem_closedBall_self (by simp)),he.sensor hd.1⟩

theorem Table.sensor_mem (x : Table N s) (he : Insertion h E)
    (hs : Far N s) (z : Point 2) (hz : ‖z‖ ≤ N+3) :
    x.sensor he hs z hz ∈ Insertion.family h (margin N) (N+1) s :=
  hs.separated x hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
