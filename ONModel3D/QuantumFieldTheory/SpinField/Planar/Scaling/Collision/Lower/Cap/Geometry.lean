module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word

/-! At fixed positive radii the mixture, its reflection, and the
reflected origin occupy three disjoint intervals of the first coordinate.
Only the distance between different intervals is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cap

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit spot reflect table Pos)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (Dose mirrorDose_support)
open scoped Topology

def left (c Δ : ℝ) (B : Finset ℝ) (p : List Bool) (a : Stage) : List Dose :=
  List.replicate (p.count false) (reflect (wall c) (mix Δ B) a)

def right (c Δ : ℝ) (B : Finset ℝ) (n : List Bool) (a : Stage) : List Dose :=
  n.map (Descent.labels (reflect (wall c) (spot 0) a) (mix Δ B a))

def leftAt (c : ℝ) (Γ : Ring.Gauge) (B : Finset ℝ) (p : List Bool) (a : Stage) : List Dose :=
  List.replicate (p.count false) (reflect (wall c) (mixAt Γ B) a)

def rightAt (c : ℝ) (Γ : Ring.Gauge) (B : Finset ℝ) (n : List Bool) (a : Stage) : List Dose :=
  n.map (Descent.labels (reflect (wall c) (spot 0) a) (mixAt Γ B a))

theorem direct_eq_at (ν : State) (z : UnitFn) (c : ℝ) (Γ : Ring.Gauge) (B : Finset ℝ) (p n : List Bool) (a : Stage) :
    direct ν z c a (mixAt Γ B a) p n =
      table ν z a.2 (List.replicate (p.count true) (spot 0 a) ++ leftAt c Γ B p a)
        (rightAt c Γ B n a) := by
  have hp : p.Perm (Descent.row (p.count true) (p.count false)) := by
    refine List.perm_iff_count.mpr fun b => ?_
    cases b <;> simp [Descent.row, List.count_replicate]
  have hm := hp.map (Descent.labels (spot 0 a) (reflect (wall c) (mixAt Γ B) a))
  rw [Descent.map_labels_row] at hm
  exact Cloud.table_perm ν z a.2 hm (List.Perm.refl _)

theorem direct_eq (ν : State) (z : UnitFn) (c Δ : ℝ) (B : Finset ℝ) (p n : List Bool) (a : Stage) :
    direct ν z c a (mix Δ B a) p n =
      table ν z a.2 (List.replicate (p.count true) (spot 0 a) ++ left c Δ B p a)
        (right c Δ B n a) :=
  direct_eq_at ν z c (Ring.homogeneous Δ) B p n a

private theorem coord (x y : Point 2) : x 0 - y 0 ≤ dist x y :=
  (le_abs_self _).trans ((norm_le_pi_norm (x - y) 0).trans_eq (dist_eq_norm _ _).symm)

variable {c Δ δ : ℝ} {B : Finset ℝ}

private theorem ranges (hδ : 0 < δ)
    (hr : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8)
    (hz : ∀ᶠ a in (cluster : Filter Stage), ∀ i ∈ (mix Δ B a).support,
      ∃ r ∈ B, point a.2 i ∈ (zone Δ r).region) :
    ∀ᶠ a in (cluster : Filter Stage),
      (∀ i ∈ (mix Δ B a).support, 2*δ ≤ point a.2 i 0 ∧ point a.2 i 0 ≤ c/4) ∧
      (∀ i ∈ (reflect (wall c) (mix Δ B) a).support,
        c ≤ point a.2 i 0 ∧ point a.2 i 0 ≤ 2*c - 2*δ) ∧
      (∀ i ∈ (reflect (wall c) (spot 0) a).support, 2*c - δ ≤ point a.2 i 0) := by
  have hs := ((Cloud.smooth_spot 0).reflect le_rfl (wall c)).located.mono cluster_le
  filter_upwards [hz, (unit_zero (mesh_limit.mono_left cluster_le)).eventually_le_const hδ,
    hs δ hδ] with a ha hu hs'
  have hmix (i) (hi : i ∈ (mix Δ B a).support) :
      14*δ ≤ point a.2 i 0 ∧ point a.2 i 0 ≤ c/4 := by
    obtain ⟨r,hrB,hi⟩ := ha i hi
    obtain ⟨hl,hu⟩ := hr r hrB
    obtain ⟨hx,hy⟩ := zone_time (lt_of_lt_of_le (by positivity) hl) hi
    constructor <;> linarith only [hl, hu, hx, hy, hδ]
  refine ⟨fun i hi => ⟨by linarith only [hδ, (hmix i hi).1], (hmix i hi).2⟩, ?_, ?_⟩
  · intro i hi
    rw [reflect, mirrorDose_support] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have he : point a.2 ((wall c).flip a.2 j) 0 =
        ((wall c).height a.2 : ℝ) * NonGaussian.Harmonic.Spatial.unit a.2 - point a.2 j 0 :=
      (wall c).point_flip_axis _ _
    have herr := abs_le.mp ((wall c).height_error a.2)
    change c ≤ point a.2 ((wall c).flip a.2 j) 0 ∧
      point a.2 ((wall c).flip a.2 j) 0 ≤ 2*c - 2*δ
    rw [he]
    obtain ⟨hl,hh⟩ := hmix j hj
    simp only [wall] at herr ⊢
    constructor <;> linarith only [hl, hh, hu, herr.1, herr.2, hδ]
  · intro i hi
    have h := (coord ((wall c).mirror 0) (point a.2 i)).trans_lt
      ((dist_comm _ _).trans_lt (hs' i hi))
    rw [mirror_apply, Pi.zero_apply, sub_zero] at h
    linarith only [h]

theorem separated (p n : List Bool) (hδ : 0 < δ) (hc : δ ≤ c/16)
    (hr : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8)
    (hm : ∀ᶠ a in (cluster : Filter Stage), mass (mix Δ B a) ≤ 1)
    (hz : ∀ᶠ a in (cluster : Filter Stage), ∀ i ∈ (mix Δ B a).support,
      ∃ r ∈ B, point a.2 i ∈ (zone Δ r).region) :
    ∀ᶠ a in (cluster : Filter Stage),
      (left c Δ B p a).length + (right c Δ B n a).length = p.count false + n.length ∧
      Pos (left c Δ B p a) ∧ Pos (right c Δ B n a) ∧
      (∀ u ∈ left c Δ B p a ++ right c Δ B n a, mass u ≤ 1 ∧
        ∀ i ∈ u.support, δ + δ ≤ point a.2 i 0) ∧
      (∀ u ∈ left c Δ B p a, ∀ v ∈ right c Δ B n a,
        ∀ i ∈ u.support, ∀ j ∈ v.support, δ ≤ dist (point a.2 i) (point a.2 j)) := by
  filter_upwards [hm, ranges hδ hr hz] with a hm' hs
  obtain ⟨hnear,hmid,hfar⟩ := hs
  have hl {u} (hu : u ∈ left c Δ B p a) : u = reflect (wall c) (mix Δ B) a :=
    List.eq_of_mem_replicate hu
  have hn {v} (hv : v ∈ right c Δ B n a) :
      v = mix Δ B a ∨ v = reflect (wall c) (spot 0) a := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨by simp [left,right], ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [hl hu]
    exact Descent.mirror_nonneg _ _ (mix_nonneg Δ B a)
  · intro v hv
    rcases hn hv with rfl | rfl
    · exact mix_nonneg Δ B a
    exact Descent.mirror_nonneg _ _ (Cloud.cube_prob a.2 0 a.1).1
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hl hu, reflect, mass_mirror]
      exact ⟨hm', fun i hi => by linarith only [hc, hδ, (hmid i hi).1]⟩
    rcases hn hu with rfl | rfl
    · exact ⟨hm', fun i hi => by linarith only [(hnear i hi).1]⟩
    rw [reflect, mass_mirror, mass_spot]
    exact ⟨le_rfl, fun i hi => by linarith only [hc, hδ, hfar i hi]⟩
  · intro u hu v hv i hi j hj
    rw [hl hu] at hi
    obtain ⟨h1,h2⟩ := hmid i hi
    rcases hn hv with rfl | rfl
    · exact le_trans (by linarith only [hc, hδ, h1, (hnear j hj).2]) (coord _ _)
    rw [dist_comm]
    exact le_trans (by linarith only [h2, hfar j hj]) (coord _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cap
end
