module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An actual disk action on the vacuum yields a sequence of local
positive readings. Transposing the selected kernel accounts for the
orientation of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output output_propagate)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel borel_wave transition transition_bound)
open Thermal.Exclusion.Detection.Positive (Board size)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {C : Frame P (u : Filter ℕ)} {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    {N : ℕ → ℕ} {X : ℕ → Observable} {a b t U : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E → H} {x : H} {v o : P.E}

open Thermal.Exclusion.Detection.Positive.Cross (stepped fitted)
open Thermal.Exclusion.Detection.Positive.Disk (Lattice origin)
open Thermal.Exclusion.Detection.Positive.Disk.Cone (Realizes)
open Thermal.Exclusion.Detection.Mixing (transition_embed_pow)
open Thermal.Exclusion.Detection.Positive (size_large read_depends heat_le)
open Stress.Fixed.Construction (predictionComparison)

/-- A zero-time vector that can be read at all later planes by one
local sequence with controlled absolute prediction. -/
def Inserted (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (b : ℝ) (v : P.E) : Prop :=
  ∃ X, Priced ↑u (fun n => 2 * size b (N n)) X 1 ∧
    ∀ q : ℕ → ℕ, (∀ᶠ n in u, 1 ≤ q n) →
      Tendsto (fun n => dist (borel (q n) (X n)) ((transition ^ (q n)) (C.lift n v))) u (𝓝 0)

theorem lattice {χ : P.Charge} (hn : Tendsto N u atTop) (hb : 0 < b)
    (r : Lattice u N b P χ) (hC : r.frame = C)
    (ho : Realizes r.frame (fun _ => origin) o) : Inserted C N b (r.action o) := by
  let B := r.table hn hb
  obtain ⟨K,T,hK⟩ := B.board.select hn hb
  let X (n : ℕ) := Positive.read _ (Board.adj K n)
  refine ⟨fun n => X n,?_,fun q hq => ?_⟩
  · filter_upwards [hK.dual.kernel] with n h
    exact ⟨IsBoundedObservable.of_continuous (X n).continuous,read_depends (r.width n) _,
      Positive.first (r.width n) h.2.2.2⟩
  have hv := r.acts.forward _ _ ho
  rw [hC] at hv
  have hf := fitted hK.dual (.of_forall B.isometry) hq
  have hw := hf.add hv
  rw [zero_add] at hw
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hw
  rw [borel_wave,B.second]
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ?_)
  change dist (Positive.Cross.Plane.embed (B.backward n (q n))) _ ≤ _
  rw [Positive.Disk.Table.backward,← transition_embed_pow]
  exact heat_le transition_bound _ _ _

theorem Inserted.reading (h : Inserted C N b v) (he : Width.Evolution C S N j J l p)
    (hb : 0 < b) (hba : b ≤ a)
    (hv : p b (j v) = output J l p b x) :
    ∃ X, Priced ↑u (fun n => 2 * size b (N n)) X 1 ∧
      Represents C N j J l p a X (evolve J l p (b/a) x) := by
  obtain ⟨Y,hY,hread⟩ := h
  refine ⟨Y,hY,fun t ht => ?_⟩
  have ha := hb.trans_le hba
  have ht' := ha.trans_le ht
  obtain ⟨z,hz,hz'⟩ := he.advance _ ht' v
  refine ⟨z,?_,fun q hq => ?_⟩
  · have hr : a/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos ha ht',div_le_one_of_le₀ ht ht'.le⟩
    have hr' : b/a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb ha,div_le_one_of_le₀ hba ha.le⟩
    rw [he.heats.radial_mul hr hr',show a/t*(b/a) = b/t by field_simp,← output_propagate
      he.heats hb (hba.trans ht),← hv,← he.heats.add _ _ (sub_nonneg.mpr (hba.trans ht)) hb.le,
      sub_add_cancel,hz]
  have hl := (hread q (stepped ht' hq)).add (hz' q hq)
  rw [add_zero] at hl
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) hl

def room (n : ℕ) := n / 16

theorem size_room (hn : Tendsto N u atTop) (hb : 0 < b) (hb' : b ≤ 1/128) :
    ∀ᶠ n in u, 2*size b (N n) ≤ room (N n) := by
  filter_upwards [hn.eventually_ge_atTop 64] with n h
  rw [room,Nat.le_div_iff_mul_le (by decide)]
  have he : (64:ℝ) ≤ N n := by exact_mod_cast h
  have hh : ((size b (N n)):ℝ) < 2*b*N n+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith only [hh,he,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) (N n))]

theorem Inserted.small (h : Inserted C N b v) (he : Width.Evolution C S N j J l p)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) (hb : 0 < b)
    (hb' : b ≤ 1/128) (hba : b ≤ a) (hv : p b (j v) = output J l p b x) :
    ∃ D > (0:ℝ), ∃ X, Priced ↑u (fun n => room (N n)) X D ∧
      Represents C N j J l p a X (evolve J l p (b/a) x) := by
  obtain ⟨Y,hY,hr⟩ := h.reading he hb hba hv
  obtain ⟨D,hD,hd⟩ := predictionComparison ht
  have hs : Tendsto (fun n => 2*size b (N n)) u atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide)) (size_large hb hn)
  refine ⟨D,hD,Y,?_,hr⟩
  filter_upwards [hs.eventually hd,size_room hn hb hb',hY] with n hn' hs' hy
  refine ⟨hy.1,dependsOn_box_mono hs' hy.2.1,?_⟩
  exact (hn' _ hy.1 hy.2.1 _ hs').trans
    ((mul_le_mul_of_nonneg_left hy.2.2 hD.le).trans_eq (mul_one D))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table
end
