module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cap.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cap.Geometry

/-! Three time intervals contain the mixture, its reflected copy, and
the reflected origin at a fixed finite family of positive radii. The
mesh tends to zero along the prescribed tail for this family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cap

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage mesh_limit spot reflect Pos)
open Lower (mix mixAt mass wall zone zoneAt zone_time_at mirror_apply mix_nonneg mass_mirror mass_spot)
open Lower.Cap (left right leftAt rightAt coord)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (mirrorDose_support)

variable {U : Tail} {Γ : Ring.Gauge} {c Δ δ : ℝ} {B : Finset ℝ}

private theorem ranges (hδ : 0 < δ)
    (hr : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8)
    (hz : ∀ᶠ a in (stage U : Filter Stage), ∀ i ∈ (mixAt Γ B a).support,
      ∃ r ∈ B, point a.2 i ∈ (zoneAt Γ r).region) :
    ∀ᶠ a in (stage U : Filter Stage),
      (∀ i ∈ (mixAt Γ B a).support, 2*δ ≤ point a.2 i 0 ∧ point a.2 i 0 ≤ c/4) ∧
      (∀ i ∈ (reflect (wall c) (mixAt Γ B) a).support,
        c ≤ point a.2 i 0 ∧ point a.2 i 0 ≤ 2*c - 2*δ) ∧
      (∀ i ∈ (reflect (wall c) (spot 0) a).support, 2*c - δ ≤ point a.2 i 0) := by
  have hs := ((Cloud.smooth_spot 0).reflect le_rfl (wall c)).located.mono (cluster_le U)
  filter_upwards [hz, (unit_zero (mesh_limit.mono_left (cluster_le U))).eventually_le_const hδ,
    hs δ hδ] with a ha hu hs'
  have hmix (i) (hi : i ∈ (mixAt Γ B a).support) :
      14*δ ≤ point a.2 i 0 ∧ point a.2 i 0 ≤ c/4 := by
    obtain ⟨r,hrB,hi⟩ := ha i hi
    obtain ⟨hl,hu⟩ := hr r hrB
    obtain ⟨hx,hy⟩ := zone_time_at (lt_of_lt_of_le (by positivity) hl) hi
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

theorem separated_at (p n : List Bool) (hδ : 0 < δ) (hc : δ ≤ c/16)
    (hr : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8)
    (hp : ∀ᶠ a in (stage U : Filter Stage), 0 ≤ mixAt Γ B a)
    (hm : ∀ᶠ a in (stage U : Filter Stage), mass (mixAt Γ B a) ≤ 1)
    (hz : ∀ᶠ a in (stage U : Filter Stage), ∀ i ∈ (mixAt Γ B a).support,
      ∃ r ∈ B, point a.2 i ∈ (zoneAt Γ r).region) :
    ∀ᶠ a in (stage U : Filter Stage),
      (leftAt c Γ B p a).length + (rightAt c Γ B n a).length = p.count false + n.length ∧
      Pos (leftAt c Γ B p a) ∧ Pos (rightAt c Γ B n a) ∧
      (∀ u ∈ leftAt c Γ B p a ++ rightAt c Γ B n a, mass u ≤ 1 ∧
        ∀ i ∈ u.support, δ + δ ≤ point a.2 i 0) ∧
      (∀ u ∈ leftAt c Γ B p a, ∀ v ∈ rightAt c Γ B n a,
        ∀ i ∈ u.support, ∀ j ∈ v.support, δ ≤ dist (point a.2 i) (point a.2 j)) := by
  filter_upwards [hp, hm, ranges hδ hr hz] with a hp' hm' hs
  obtain ⟨hnear,hmid,hfar⟩ := hs
  have hl {u} (hu : u ∈ leftAt c Γ B p a) : u = reflect (wall c) (mixAt Γ B) a :=
    List.eq_of_mem_replicate hu
  have hn {v} (hv : v ∈ rightAt c Γ B n a) :
      v = mixAt Γ B a ∨ v = reflect (wall c) (spot 0) a := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨by simp [leftAt,rightAt], ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [hl hu]
    exact Descent.mirror_nonneg _ _ hp'
  · intro v hv
    rcases hn hv with rfl | rfl
    · exact hp'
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

theorem separated (p n : List Bool) (hδ : 0 < δ) (hc : δ ≤ c/16)
    (hr : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8)
    (hm : ∀ᶠ a in (stage U : Filter Stage), mass (mix Δ B a) ≤ 1)
    (hz : ∀ᶠ a in (stage U : Filter Stage), ∀ i ∈ (mix Δ B a).support,
      ∃ r ∈ B, point a.2 i ∈ (zone Δ r).region) :
    ∀ᶠ a in (stage U : Filter Stage),
      (left c Δ B p a).length + (right c Δ B n a).length = p.count false + n.length ∧
      Pos (left c Δ B p a) ∧ Pos (right c Δ B n a) ∧
      (∀ u ∈ left c Δ B p a ++ right c Δ B n a, mass u ≤ 1 ∧
        ∀ i ∈ u.support, δ + δ ≤ point a.2 i 0) ∧
      (∀ u ∈ left c Δ B p a, ∀ v ∈ right c Δ B n a,
        ∀ i ∈ u.support, ∀ j ∈ v.support, δ ≤ dist (point a.2 i) (point a.2 j)) :=
  separated_at (Γ := Ring.homogeneous Δ) p n hδ hc hr
    (Eventually.of_forall (mix_nonneg Δ B)) hm hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cap
