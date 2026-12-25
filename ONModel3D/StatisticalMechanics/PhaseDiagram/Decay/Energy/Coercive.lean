module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Input

/-! The averaging argument of summable/laplacian.md for slowly varying weights.
A failure of coercivity would give a homogeneous limit kernel with a universal
axial value and a smaller spherical mean, against its rigidity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open Radial (lap rad)
open Infrared (step)
open scoped Topology

/-- summable/laplacian.md, the second moment is coercive on the energy. -/
theorem coercive_of {G : Site → ℝ} (hr : Rigid) (h : Reflective 1 (lap (lap G)))
    (hb : ∃ C, ∀ t : ℕ, 3 ≤ t → lap (lap G) (axis t) ≤ C / (t:ℝ)^5)
    (hs : ∃ C, ∀ x k, 8 ≤ rad x → |lap (lap G) (x + step k) - lap (lap G) x| ≤
      C / rad x * lap (lap G) (axis (rad x / 4)))
    (hn : ∀ t : ℕ, 3 ≤ t → 0 ≤ lap (lap G) (axis t))
    (ha : ∀ s t : ℕ, 3 ≤ s → s ≤ t → lap (lap G) (axis t) ≤ lap (lap G) (axis s))
    (hd : ∀ x, 3 ≤ rad x → |lap (lap G) x| ≤ lap (lap G) (axis (rad x))) :
    Radial.Coercive G := by
  intro P hP0 hPs hPp hPv hPf
  have hD : Decaying (lap (lap G)) := ⟨hn,ha,hb,hd,hs⟩
  have hP : Slow (energy (lap (lap G))) P := ⟨hP0,hPs,hPp,hPv,hPf⟩
  have hJ := mass_pos
  set J := ∫ x : Point 2, bump (∑ i, x i^2) / Real.sqrt (∑ i, x i^2)^5
  have hc : 0 < 8/225 * ((32:ℝ)^4)⁻¹ * J := by positivity
  refine ⟨8/225 * ((32:ℝ)^4)⁻¹ * J / 2, by positivity, ?_⟩
  by_contra hne
  have hf := frequently_iff_neBot.1 (not_eventually.1 hne)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | ¬ 8/225 * ((32:ℝ)^4)⁻¹ * J / 2 *
    (∑' i, P n i * Radial.excess G i) ≤
      ∑' i, P n i * (Radial.moment G (i+1) - Radial.moment G i)})
  have hU1 : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hU2 := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨l,C,hC⟩ := hD.mass_size
  obtain ⟨M,-,hM⟩ := hD.regular.tame_bound hC
  obtain ⟨K,hK,hKc⟩ := hD.mass_close
  obtain ⟨B,-,hB⟩ := hD.regular.abs_bound
  have hL i : |lattice (lap (lap G)) i| ≤ K * B + M := by
    have h1 : |lattice (lap (lap G)) i - mass (lap (lap G)) i| ≤ K * B := by
      refine (hKc i).trans ?_
      have h2 := (le_abs_self _).trans (hB (i-2))
      have h3 : ((2:ℝ)^i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have h4 := (hD.regular.pos (i-2)).le
      exact mul_le_mul (mul_le_of_le_one_right hK h3) h2 h4 hK
    have h2 := abs_add_le (lattice (lap (lap G)) i - mass (lap (lap G)) i) (mass (lap (lap G)) i)
    rw [sub_add_cancel] at h2
    exact h2.trans (add_le_add h1 (hM i))
  have h1 := ((hP.null hD.regular (by simpa using tendsto_half.const_mul K) hKc).mono_left hU1).add
    (tendsto_mass hD hP hU1)
  rw [zero_add] at h1
  have h2 := hr _ (homogeneous_blow hD hP hU1 h) bump bump_continuous bump_nonneg 1 4
    one_pos fun s => bump_support
  have h3 : 8/225 * ((32:ℝ)^4)⁻¹ * J ≤
      ∫ x : Point 2, blow (lap (lap G)) P U x * bump (∑ k, x k^2) := by
    refine le_trans ?_ h2
    have := blow_axis_lower hD hP hU1
    gcongr
  obtain ⟨n,hn1,hn2⟩ := ((h1.eventually (lt_mem_nhds
    (lt_of_lt_of_le (half_lt_self hc) h3))).and hU2).exists
  refine hn2 ?_
  rw [hP.ratio_sub n hL hM, sub_add_cancel, ratio, lt_div_iff₀ (hP.pos n)] at hn1
  refine hn1.le.trans (le_of_eq (tsum_congr fun i => ?_))
  rw [moment_bump]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
