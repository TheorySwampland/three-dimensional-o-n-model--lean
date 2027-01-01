module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import Mathlib.Tactic.Linarith

/-! Use every fixed drawing on a sequence realizing the prescribed law. Its rounded wall meshes converge to the same law by the moving dilation theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open Critical NonGaussian Filter Network Stress.Fixed
open Network.Diagram (Shape Data Leg Branch Chain first)
open Cut.Lattice (wall atMark)
open Equator.Rigid (Measured axialUnit normalizedLaw normalizedKernel Growth)
open Network.Eliminate (low)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A : ℝ} {R : Spacing} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

structure Clock (ν : Collision.State) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (t : ℕ → ℝ) : Prop where
  small : Vanishing fun i => spacing (t i)
  laws : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 Q)

theorem clock_of_cluster (hQ : Q ∈ clusterLaws ν S p) : ∃ t, Clock ν S p Q t := by
  obtain ⟨a,ha,hl⟩ := hQ
  refine ⟨fun i => -Real.log (a i).val,?_,?_⟩
  · simpa only [spacing_neg_log] using ha
  simpa only [spacing_neg_log] using hl

variable (h : Clock ν S p Q t)
include h

theorem Clock.entry (hB : 0 < B) (R : Spacing) (x : Data s) (i : Branch s) :
    Tendsto (fun n => Tree.entry R (t n) B x i) atTop atTop := by
  have hd := mul_pos R.property (Diagram.positive (Nat.cast_pos.mpr hB) x (Diagram.first i))
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [h.small.eventually_lt_const
    (div_pos hd (show (0:ℝ) < (k:ℝ) + 1 by positivity))] with n hn
  have hh := (lt_div_iff₀ (show (0:ℝ) < (k:ℝ) + 1 by positivity)).mp hn
  have hh' := (mul_lt_mul_iff_right₀ (spacing (t n)).property).mp
    (hh.trans (Tree.le_entry R (t n) B x i))
  exact Nat.cast_le.mp (le_of_lt (lt_of_add_lt_add_right hh'))

theorem Clock.fits (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1)
    (hRA : 2 ≤ R.val * A) (hx : Diagram.Valid A B x) :
    ∀ᶠ n in atTop, Tree.Fits R (t n) A B x := by
  have hb := Nat.cast_pos.mp ((sq_nonneg A).trans_lt hB)
  filter_upwards [eventually_all.mpr fun i => (h.entry hb R x i).eventually_ge_atTop 8] with n hn
  exact ⟨hA,hB,hR,hRA,hn,hx⟩

theorem Clock.shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) {a : ℕ → Spacing} {d : ℝ} (hd : 0 < d)
    (ha : Tendsto (fun n => (spacing (t n)).val / (a n).val) atTop (𝓝 d)) :
    Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) := by
  let u : ℕ → Spacing := fun n => ⟨(a n).val / (spacing (t n)).val,
    div_pos (a n).property (spacing _).property⟩
  let r : Spacing := ⟨d⁻¹,inv_pos.mpr hd⟩
  have hu : Tendsto u atTop (𝓝 r) := tendsto_subtype_rng.mpr <|
    (ha.inv₀ hd.ne').congr fun _ => inv_div _ _
  have hm := (Equator.Orbit.moving_mesh hν hS hp h.small h.laws hu).1
  have he := hw.fixed hν hS hp (show Q ∈ clusterLaws ν S p from ⟨_,h.small,h.laws⟩)
    (-Real.log r.val)
  rw [Equator.Orbit.timeAct,spacing_neg_log] at he
  rw [he] at hm
  exact hm.congr fun n => congrArg _ (Subtype.ext (div_mul_cancel₀ (a n).val
    (spacing (t n)).property.ne'))

theorem Clock.at_wall (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hf : ∀ᶠ n in atTop, Tree.Fits R (t n) A B x)
    (i : Chain s) (j : ℕ) (hj : j < s.2.2 i+1) :
    Tendsto (fun n => law ν S (probeUnit ν S p) (atMark R (t n) B x i j)) atTop (𝓝 Q) := by
  let u : Cut.Atom s := .inr (i,j,0,0)
  have hu : Allowed u := ⟨hj,by norm_num [QFTInfra.Foundation.radius]⟩
  exact h.shift hν hS hp hw (unit_pos (Nat.cast_pos.mpr hf.exists.choose_spec.pos) x u)
    (approach h.small hf hu).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
