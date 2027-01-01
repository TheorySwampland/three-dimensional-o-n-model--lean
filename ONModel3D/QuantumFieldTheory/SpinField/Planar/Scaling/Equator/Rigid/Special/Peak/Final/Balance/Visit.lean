module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Balance.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Sample
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The unshifted pressure, time delay and magnetic
derivative give a single balanced interval at the chosen
visit. Both endpoints are actual profile readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Balance

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange (dilation Joint)
open Elapsed (mask difference)
variable {n x C D J K H : ℝ} {a : ℝ → ℝ → ℝ}

open Peak (Sample)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ δ C₀ : ℝ} {z : Sample}
variable {U V W₀ : ℝ}

def bill (o : Scene hν hS hp) (C D J K H : ℝ) :=
  max (H*(o.R.K+2)) ((C+(D+J))+K)

set_option maxHeartbeats 1400000 in
theorem error (hz : o.Valid z) (hn : o.threshold ≤ z.depth)
    (hd : δ ≤ 1) (hr : o.Room r δ C₀)
    (h₁ : Rim.Reading o r γ C z) (h₂ : Diagonal.Error o r γ D z)
    (h₃ : Rate.Response o r γ J z) (h₄ : Link o r γ K z)
    (hl : γ ≤ r.b_x) (hs : s ∈ Peak.Exchange.band (γ*o.depth z.L z.R z.j)) :
    let F := o.frame r z.L z.R z.j
    let w := o.window r z.L z.R z.j
    let x := γ*o.depth z.L z.R z.j
    |Step.error (chart o r z.L z.R z.j) (chart o r z.L z.R (z.j+1))
      (Step.speed (o.diff r z.L z.R z.j) (Fixed.pressure F w) (Scalar.slope F w)) s| ≤
      ((C+(D+J))+K)*exp (-(2*x)) := by
  intro F w x
  let M := o.depth z.L z.R z.j
  let n := r.b_x*M
  let h := exp (-(r.b_h*M))
  let a := o.diff r z.L z.R z.j
  obtain ⟨hM,_,hA⟩ := Scene.interior hz hn
  have hρ : 0 < F.ρ := pow_pos (exp_pos _) 2
  have hw : 0 < w.f := exp_pos _
  have hL : 0 < w.L := exp_pos _
  have hj := Scene.diff_joint hd hr hz hn x
  have hb : s ∈ Peak.Exchange.band n :=
    Peak.Exchange.band_mono (mul_le_mul_of_nonneg_right hl hM) hs
  have h₅ := price (n := n) (h := h) hν hρ hA hw hL hj hs
    (h₁ s hs) (D := D*exp (-(2*x))) (J := J*exp (-(2*x)))
    (fun t ht => h₂ t ht s hs) (fun t ht => h₃ t ht s hb)
  have he' : chart o r z.L z.R z.j s = entry F w n h 0 s := by
    rw [chart,Fixed.positive _ ((exp_pos _).trans_le hs.1)]
    rfl
  rw [Step.error,he',show entry F w n h 0 s-chart o r z.L z.R (z.j+1) s-
    Step.primitive (Step.speed a (Fixed.pressure F w) (Scalar.slope F w)) 1 s =
    totalError F w n h a s + (entry F w n h 1 s-chart o r z.L z.R (z.j+1) s) by
      unfold totalError; ring,add_mul,add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add h₅ (h₄ s hs))

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
