module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Endpoint

/-! The two local records of Fl12 constructed directly from the sampled
bonds. The comparison applies to their simultaneous success, including
the mass threshold at both ends, uniformly at all finite doses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Filter MeasureTheory NonGaussian
open Bond (Sample)
open Thermal.Ring (radius)
open scoped Topology

variable {B K n : ℕ} {p : Wall.Pair} {v : Belt Sample B K}

/-- Both ends read the same bond sample in their own annuli. -/
def frame (p : Wall.Pair) (B K n : ℕ) (M : Bool × Bool → Set Sample) : Wall.Frame Sample where
  pair := p
  record e := Bond.record (Wall.active B K n e) (Wall.scale B K e) n
  miss := M

theorem sites_subset (hg : Wall.Geometry p B K n) (e : Bool) :
    sites (Wall.scale B K e) n ⊆ Wall.active B K n e := by
  intro x hx
  have hb : (2 : ℝ) ≤ B := by
    have h := hg.collar
    exact_mod_cast (show 2 ≤ B by omega)
  have ht : 0 ≤ Wall.scale B K e := by
    cases e
    · exact (Ring.inner_pos hg.collar hg.size).le
    · exact zero_le_one
  obtain ⟨h₁, h₂⟩ := mem_sites.mp hx
  rw [Wall.mem_active hg.size hg.fits]
  have hp := mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · exact (div_le_div_of_nonneg_left hp zero_lt_two hb).trans
      (h₁.trans (le_add_of_nonneg_right zero_le_one))
  · linarith only [h₂, mul_le_mul_of_nonneg_right hb hp]

theorem frame_local (hs : v.spin = Prod.fst) (hg : Wall.Geometry p B K n)
    (M : Bool × Bool → Set Sample) (m : ℝ) (e : Bool) :
    Bond.Local (Wall.active B K n e) ((frame p B K n M).event v n m e) := by
  rw [Wall.Frame.event, hs]
  exact Bond.local_endpoint (sites_subset hg e) m

theorem frame_experiment (hs : v.spin = Prod.fst)
    (hv : v.law n betaChi = law K (radius B K n) betaChi)
    (hg : Wall.Geometry p B K n) (M : Bool × Bool → Set Sample) (m : ℝ) :
    (frame p B K n M).Experiment v n m (Bond.kernel (fun _ => betaChi)) :=
  experiment hs hv hg (frame_local hs hg M m)

variable {ι : Type*} {l : Filter ι} {u : ι → ℕ} {P : ι → Wall.Pair}
  {M : ι → Bool × Bool → Set Sample} {m d : ℝ}

theorem charged (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n betaChi = law K (radius B K n) betaChi)
    (hu : Tendsto u l atTop) (hg : ∀ᶠ i in l, Wall.Geometry (P i) B K (u i))
    (hp : Tendsto (fun i => ∫ σ, (P i).source σ ∂Wall.vacuum) l (𝓝 1))
    (hd : ∀ e, Nonempty (Wall.Detection l v u
      (fun i => frame (P i) B K (u i) (M i)) m e)) :
    Charged l v u d (fun i => (frame (P i) B K (u i) (M i)).trial v (u i) m d) :=
  Wall.charged hu (hg.mono fun i hi => ⟨_, frame_experiment hs (hv _) hi (M i) m⟩) hp hd

/-- Fl12 (2), in the common geometric normalization of the two walls.
After choosing the lattice threshold, every weakening of the middle
temperature has the same lower bound on the joint good event. -/
theorem lower (ht : Current.BoundedTwist) :
    ∃ c > (0 : ℝ), ∀ {B K : ℕ} (v : Belt Sample B K),
      v.spin = Prod.fst → (∀ n β, v.law n β = law K (radius B K n) β) →
      ∀ (l : Filter ι) (u : ι → ℕ) (P : ι → Wall.Pair)
        (M : ι → Bool × Bool → Set Sample) (m d : ℝ),
      Tendsto u l atTop → (∀ᶠ i in l, Wall.Geometry (P i) B K (u i)) →
      Tendsto (fun i => ∫ σ, (P i).source σ ∂Wall.vacuum) l (𝓝 1) →
      (∀ e, Nonempty (Wall.Detection l v u (fun i => frame (P i) B K (u i) (M i)) m e)) →
      ∀ᶠ i in l, ∀ β ∈ Set.Icc 0 betaChi,
        let a := (frame (P i) B K (u i) (M i)).trial v (u i) m d
        c * weight B K d ≤ (a.tilt v.spin (v.law (u i) β)).real a.good := by
  obtain ⟨D, hD, h⟩ := deletion ht
  refine ⟨1 / 2 / D, by positivity, ?_⟩
  intro B K v hs hv l u P M m d hu hg hp hd
  have hc := charged (d := d) hs (fun n => hv n _) hu hg hp hd
  filter_upwards [hc.eventually_good, hg] with i hi hgeom β hβ
  have hdel := h v hs (hv (u i)) (frame (P i) B K (u i) (M i)) m d hgeom
    (frame_local hs hgeom (M i) m) β hβ
  rw [show 1 / 2 / D * weight B K d = weight B K d / 2 / D by ring]
  exact (div_le_iff₀' hD).mpr (hi.trans hdel.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
