module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Exact

/-! A probe scale may shrink only along a finer visit filter. Its
trajectory cannot be tested on the original filter. Use the existing
moving equation on the probe positions and the same stationary inverse
to establish the comparison there, without solving for new coefficients. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Asymptotics Filter Reference Meet Meet.Green Meet.Resolvent Meet.Posterior
open Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l L : Filter ι}

theorem Meet.Trajectory.Growth.filter_mono {g : ι → ℤ → FormalMultilinearSeries ℝ E F}
    (h : Growth l g) (hl : L ≤ l) : Growth L g := by
  intro k γ hγ
  obtain ⟨C,hC,he⟩ := h k γ hγ
  exact ⟨C,hC,he.filter_mono hl⟩

namespace Speed.Depth.Radial.Magnetic.Actual.Label

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {b : Base ι E F}
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : Potential S U A P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

set_option maxHeartbeats 680000 in
theorem Exact.subfilter [CompleteSpace F] [FiniteDimensional ℝ X]
    (hx : Exact l n b r) (hr : Compare.Response l n b m D r)
    (h : SplitRight T) (hρ : 0 < ρ) (hm : Mass b m)
    (hC : ‖C.comp (remove m u)‖ < 1) (hD : Separates T.anchor B (C.comp (remove m u)) D)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ +
        (‖A-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l b.law) (hT : Growth l b.forward) (hU : Growth l b.posterior)
    (hl : L ≤ l) : Compare.Response L n b m D r := by
  have hs := hr.growth.filter_mono hl
  have ht : Mass.Tangent m L n r := hr.tangent.filter_mono hl
  refine ⟨hs,ht,hr.zero,fun k v => (hr.pin k v).filter_mono hl,
    fun y k hk => (hr.center y k hk).filter_mono hl,?_,
    fun i => (hr.equation i).filter_mono hl,?_⟩
  · intro k v j
    obtain ⟨x,hx⟩ := hr.limit k v j
    exact ⟨x,hx.mono_left hl⟩
  obtain ⟨_,γ,hγ,_,K',hK,hL,T',_,hD'⟩ := Coupling.build h hρ hC hD
  have hc : ∀ᶠ s in L, 0 ≤ δ s ∧ Close (interval (n s)) (current A B)
      (nextLayer E (C.comp (remove m u))) (b.currentRow s) (restricted b m u s) (δ s) :=
    (he.filter_mono hl).mono fun _ hs => ⟨hs.1,Coupling.close hs.2⟩
  have hg := (b.growth hQ hT hU).filter_mono hl
  intro a y v p ha hn hy hv hp
  have hi := b.state_input hv.potential hv.functional
  have hu' := b.updates ha (hU.filter_mono hl) hv.potential hv.functional hv.taylor
  filter_upwards [eventually_ge_atTop 1] with k hk
  constructor
  · have hpin : (fun s => reading E D (Trajectory.difference (b.state v p) r y k s 0))
        =O[L] rate a (k+1) := by
      refine IsBigO.trans ?_ ((hv.pin (k+1)).trans
        (((scale_rate ha).pow (k+1)).congr_right ?_))
      · apply IsBigO.of_bound 1
        filter_upwards [(hr.center y k hk).filter_mono hl] with s h₀
        rw [one_mul,Trajectory.difference,map_sub]
        exact le_of_eq (congrArg (fun z => ‖D (p s 0 - b.law s 0) - z‖) h₀)
      intro s
      rw [rate_pow,one_mul,Nat.cast_add,Nat.cast_one]
    intro j
    refine source_congr (hm.defect_eq ht hp ha hn u v y k) ?_
    exact Posterior.tests (M := T'.mode) (D := reading E D) hD' hγ hK hL ha hn
      (hd.mono_left hl) hc (Trajectory.small ha hy hi hs hr.zero k) hpin j
  intro i
  refine Trajectory.equation ha hy hi hs hr.zero hg b.one hu' i ?_
  filter_upwards [hx.filter_mono hl,hn.inside ha i,hn.inside ha (i.next ha)] with s hs hi hj
  exact hs _ hi hj

end Speed.Depth.Radial.Magnetic.Actual.Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
