module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Middle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Positive

/-! The squared distance between two readings in the real fiber
uses only three lattice mirror norms. In particular this identity
does not require a linear extension of the map into the full space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter StatisticalMechanics Stress.Fixed
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (borel borel_step borel_pow transition_range
  transition_embed_pow Priced)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Detection.Positive.Cross.Block (norm_limit sub_near)
open Thermal.Exclusion.Detection.Positive.Cross.Plane (embed State heat)
open Thermal.Exclusion.Detection.Positive.Cross.Turn (symmetric)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open scoped Topology InnerProductSpace

theorem borel_middle {X : Observable} {n r : ℕ} (h : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hr : r < n) (m : ℕ) :
    ‖borel n X - borel (n + (m + m)) X‖ ^ 2 =
      ‖borel n X‖ ^ 2 - 2 * ‖borel (n + m) X‖ ^ 2 + ‖borel (n + (m + m)) X‖ ^ 2 := by
  have hl {k : ℕ} (hk : r ≤ k) : DependsOn X (Stiffness.Markov.lower 2 (k : ℤ)) :=
    hs.mono fun _ he => (Construction.Displacement.coord_le he 2).2.trans (Int.ofNat_le.mpr hk)
  have h₀ : ∃ x : State, borel n X = embed x := by
    have ha := borel_step h (hl (show r ≤ n - 1 by omega))
    rw [Nat.sub_add_cancel (by omega)] at ha
    rw [ha]
    exact transition_range _
  obtain ⟨x, hx⟩ := h₀
  have hb := hl hr.le
  rw [norm_sub_sq_real, borel_pow h hb, borel_pow h hb, hx, transition_embed_pow,
    transition_embed_pow, embed.inner_map_map, embed.norm_map, embed.norm_map, embed.norm_map,
    ← real_inner_self_eq_norm_sq ((heat ^ m) x), symmetric, pow_add]
  rfl

variable {ι : Type*} {u : Filter ι} [u.NeBot] {P : Fiber} {C : Frame P u}
    {N r : ι → ℕ} {X : ι → Observable} {x y z : P.E} {b t δ U : ℝ}

theorem reading_middle (hn : Tendsto N u atTop)
    (hr : Tendsto (fun i => (r i : ℝ) / N i) u (𝓝 b))
    (ht : 0 < t) (hb : b < t) (hd : 0 < δ) (hX : Priced u r X U)
    (hx : ∀ q : ι → ℕ, Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 t) →
      Tendsto (fun i => dist (borel (q i) (X i)) (C.lift i x)) u (𝓝 0))
    (hy : ∀ q : ι → ℕ, Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 (t + δ)) →
      Tendsto (fun i => dist (borel (q i) (X i)) (C.lift i y)) u (𝓝 0))
    (hz : ∀ q : ι → ℕ, Tendsto (fun i => (q i : ℝ) / N i) u (𝓝 (t + δ / 2)) →
      Tendsto (fun i => dist (borel (q i) (X i)) (C.lift i z)) u (𝓝 0)) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖z‖ ^ 2 + ‖y‖ ^ 2 := by
  let a (i : ι) := ⌊t * (N i : ℝ)⌋₊
  let m (i : ι) := ⌊δ / 2 * (N i : ℝ)⌋₊
  have ha : Tendsto (fun i => (a i : ℝ) / N i) u (𝓝 t) := radius_limit hn ht
  have hm : Tendsto (fun i => (m i : ℝ) / N i) u (𝓝 (δ / 2)) := radius_limit hn (half_pos hd)
  have ha₁ := hx _ ha
  have ha₂ := hy (fun i => a i + (m i + m i))
    (by simpa only [Nat.cast_add, add_div, add_halves] using ha.add (hm.add hm))
  have ha₃ := hz (fun i => a i + m i)
    (by simpa only [Nat.cast_add, add_div] using ha.add hm)
  have hv := ((norm_limit ha₁).pow 2).sub (((norm_limit ha₃).pow 2).const_mul 2)
  refine tendsto_nhds_unique ((norm_limit (sub_near ha₁ ha₂)).pow 2)
    ((hv.add ((norm_limit ha₂).pow 2)).congr' ?_)
  filter_upwards [hX, (time_order hn hr ha hb).1] with i hi hr'
  exact (borel_middle hi.1 hi.2.1 hr' (m i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
