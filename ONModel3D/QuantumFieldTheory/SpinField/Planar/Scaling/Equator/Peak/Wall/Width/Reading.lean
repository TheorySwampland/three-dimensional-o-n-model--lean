module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power

/-! A plane reading in the physical space is independent of the
lattice approximation to the height. The lattice transfer then carries
it to each later plane by the physical heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open Filter Stress.Fixed StatisticalMechanics
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Advances Priced borel borel_pow transition_bound)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology

variable {ι : Type*} {u : Filter ι} {P : Fiber} {C : Frame P u} {N r : ι → ℕ}
    {X : ι → Observable} {a b t U : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H}

/-- Strong convergence to a physical plane vector at height t. -/
def Reading (C : Frame P u) (N : ι → ℕ) (j : P.E → H) (X : ι → Observable) (t : ℝ) (x : H) : Prop :=
  ∃ z : P.E, j z = x ∧ ∀ q : ι → ℕ, Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 t) →
    Tendsto (fun i => dist (borel (q i) (X i)) (C.lift i z)) u (𝓝 0)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem Reading.unique [u.NeBot] (h : Reading C N j X t x) (h' : Reading C N j X t y)
    (hn : Tendsto N u atTop) (ht : 0 < t) : x = y := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := h'
  have hlim := (hz _ (radius_limit hn ht)).add (hw _ (radius_limit hn ht))
  rw [add_zero] at hlim
  have he : ‖z-w‖ = 0 := by
    refine tendsto_nhds_unique (C.norm (z-w)) (squeeze_zero (fun _ => norm_nonneg _) ?_ hlim)
    intro i
    rw [map_sub,← dist_eq_norm,dist_comm (borel _ _) (C.lift i z)]
    exact dist_triangle _ _ _
  rw [sub_eq_zero.mp (norm_eq_zero.mp he)]

omit [InnerProductSpace ℂ H] in
theorem Reading.norm (h : Reading C N j X t x) (hj : ∀ z, ‖j z‖ = ‖z‖)
    {q : ι → ℕ} (hq : Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 t)) :
    Tendsto (fun i => ‖borel (q i) (X i)‖) u (𝓝 ‖x‖) := by
  obtain ⟨z,rfl,hz⟩ := h
  rw [hj]
  refine (C.norm z).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (hz q hq))
  rw [dist_comm,Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

/-- The plane vector corresponding to a radial vector at radius t. -/
def output (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (t : ℝ) (x : H) : H :=
  l (Real.log (2*t)) (J.push (p 1) x)

theorem output_injective (h : Heats J l p) (t : ℝ) :
    Function.Injective (output J l p t) := by
  intro x y he
  have he' : p 1 (J.act x) = p 1 (J.act y) :=
    J.act.injective ((l (Real.log (2*t))).injective he)
  exact J.act.injective (sub_eq_zero.mp (h.heat_injective zero_le_one (by rw [map_sub,he',sub_self])))

variable [CompleteSpace P.E] {S : Thermal.Exclusion.Delete.Exterior.Motion P}

/-- The physical meaning of the terminal map and the lattice transfer. -/
structure Evolution (C : Frame P u) (S : Thermal.Exclusion.Delete.Exterior.Motion P) (N : ι → ℕ)
    (j : P.E → H) (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) : Prop where
  heats : Heats J l p
  norm : ∀ z, ‖j z‖ = ‖z‖
  terminal : ∀ t z, j (S.terminal t z) = output J l p t (j z)
  advance : ∀ s > (0:ℝ), ∀ z, ∃ w, j w = p s (j z) ∧
    ∀ q : ι → ℕ, Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 s) → Advances C C q z w

theorem Reading.later (h : Reading C N j X a x) (he : Evolution C S N j J l p)
    (hn : Tendsto N u atTop) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hx : Priced u r X U) (hba : b < a) (ha : 0 < a) (hat : a ≤ t) :
    Reading C N j X t (p (t-a) x) := by
  rcases hat.eq_or_lt with rfl | hat
  · rwa [sub_self,he.heats.zero]
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,hw,had⟩ := he.advance _ (sub_pos.mpr hat) z
  refine ⟨w,hw,fun q hq => ?_⟩
  let v (i : ι) := ⌊a * N i⌋₊
  have hv : Tendsto (fun i => (v i:ℝ)/N i) u (𝓝 a) := radius_limit hn ha
  obtain ⟨h₁,h₂⟩ := time_order hn hv hq hat
  have hm := (hz _ hv).add (had _ h₂)
  rw [add_zero] at hm
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hm
  filter_upwards [hx,(time_order hn hr hv hba).1,h₁] with i hi hi' hq'
  have hs : DependsOn (X i) (Stiffness.Markov.lower 2 (v i:ℤ)) :=
    hi.2.1.mono fun _ h => (Construction.Displacement.coord_le h 2).2.trans
      (Int.ofNat_le.mpr hi'.le)
  have hb := borel_pow hi.1 hs (q i-v i)
  rw [Nat.add_sub_of_le hq'.le] at hb
  rw [hb]
  exact (dist_triangle _ _ _).trans
    (add_le_add (Thermal.Exclusion.Detection.Positive.heat_le transition_bound _ _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
end
