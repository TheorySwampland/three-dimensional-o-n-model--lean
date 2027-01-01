module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Calibration

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regular.Real

/-! Preserve continuity of the released residual.
 The full family of one-site corrections uses the same scale,
operator and compact price. The edit fee and the observation
neighbourhood are allowed to depend on the selected finite block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Finset Filter Network Network.Flow
open Slot (Mass)
open Network.Eliminate (low)
open Letter.Period.Magnetic
open Report (Step Grading Replacement Fourier tile Active site site_mem colors vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration (level level_eq)
open Acceleration.Menu (Bounded constant)
open Carrier.Spin (Central)
open Meet.Terminal (rule)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [Nonempty A]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {v₀ Δ σ u r t C D α p d ε H : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

local notation "E" => Mass X.F u
local notation "Z" => Table.Map X.F.Tone × (A → E)

set_option maxHeartbeats 1100000 in
theorem regular_calibration (W : Width X.F u v₀) (hβ : X.F.period = width β)
    (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (hd : 3 ≤ d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F η.val ≤ σ)
    (hr : 0 ≤ r) (hrt : r < t) (ht : t < u) (hC : 0 < C)
    (mark : Fin 2 → A → ℝ) (hε : 0 < ε) (hH : 0 < H) :
    let R := X.replacement g sp k
    ∃ G : ℝ, ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ (K : Reference.Channel (width m) A) (hc : Meet.Mixing.Interior K),
        Expansion K mark Δ C r → Central m (Local.border m t) (rule hc) ∧
        ∃ b : Buffer X.F m u v₀ t,
        ∀ U : A → E, ‖U‖ ≤ H → ε ≤ |R.scalar mark R.base U| →
        ∃ J ≥ (1:ℝ), ∀ᶠ x : Z in 𝓝 (R.base,U),
        (∑ i, x.2 i = vacuum X.F u η) →
        Mark.Orbit.project (colors mark x.2) = colors mark x.2 →
        ∀ t₀ : High.Interpret.Stamp X.h X.m.a X.o x.1, X.Observed g k x.1 t₀ →
        Regular b X.h (X.F.put X.o η.width x.1) x.2 hc J
          (G * (width m:ℝ)^(Δ-d)) := by
  intro R
  have ht' := ht.trans X.h.upper
  obtain ⟨b₀⟩ := Local.reserve X.large hr hrt ht'
  obtain ⟨w,j,n,l,K₀,hK₀,D₀,h₀⟩ := Ready.uniform X hβ b₀ (R := R) (X.leg sp g k) mark ε H
  let T := (‖R.scalar mark R.base‖ + 1) * H
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨D,G,hG⟩ := fixed_cost X W hβ hr hrt ht hC R mark sp.positive.le g.positive hs hη T
  let L := (l+1) + b₀.cut + 2
  let c := allowance X.m (X.F.ratio.val^d) K₀ L
  have hp : Δ+2*σ ≤ 3 := by linarith only [g.positive,hs]
  refine ⟨4*Bundle.cost A C (c^3*G) (Δ+3*σ),?_⟩
  filter_upwards [hG,eventually_gt_atTop b₀.cut] with N hN hn₀
  have hn := hn₀.le
  intro m K hc hex
  obtain ⟨B,hB,hb⟩ := Ready.bands X hβ b₀ hn
  obtain ⟨b,Θ,_,S,ho,hm,hη',hR,hC',ha,hP,hD,hcost⟩ := hN K hc hex
  have hr' : 0 ≤ S.r := hR.symm ▸ hr
  have hrt' : S.r ≤ t := hR.symm ▸ hrt.le
  refine ⟨Ready.support hc hr' hrt' ht' hP,b,fun U hu he => ?_⟩
  have hy : Bounded R mark ε H U := ⟨g.positive,hε,hH,he,hu⟩
  have hz : S.op.base = R.base := by rw [ho]
  have hi : ‖(S.scalar S.op.base U,U)‖ ≤ T := by
    rw [Step.scalar,hm,ho]
    rw [Prod.norm_def]
    unfold T
    rw [add_mul,one_mul]
    exact max_le (((R.scalar mark R.base).le_opNorm_of_le hu).trans
      (le_add_of_nonneg_right hH.le)) (hu.trans (le_add_of_nonneg_left (by positivity)))
  have hL : (l+1) + (N-(N-b₀.cut)) + 2 ≤ L := by rw [Nat.sub_sub_self hn]
  have hbu : S.r + (tile X.F m (N-b₀.cut)).val < u := by rw [hR]; exact lt_of_le_of_lt hb ht
  obtain ⟨J,hJ,hj⟩ := regular_result (w := w) (j := j) (n := n) (b := b) X S (show 1 ≤ N-b₀.cut by omega) (show 1 ≤ l+1 by omega) hc hP ha hr' ht' hrt'
    hB hbu (constant X hy) ho hm hη' (by linarith only [hd]) (zero_le_one.trans hK₀)
    hL D₀ U hz hD hT (by linarith only [hs,g.positive]) hi
  rw [hz,hR,hC',hcost] at hj
  have hcol := Release.colors_along (A := A) (Θ := Θ) (n := m) (k := k) X hd g hp sp
  have hv : Tendsto Prod.fst (𝓝 (R.base,U)) (𝓝 X.base) := continuousAt_fst.tendsto
  refine ⟨J,hJ,?_⟩
  filter_upwards [hj,h₀ N hn U hy,hv.eventually hcol] with x hx hph hcol' hsum hinv t₀ hobs
  exact hx (fun a ha => hph a (by omega)) hsum t₀ hobs.magnetic.similar
    (hcol' t₀ hobs.magnetic S ho _ (by rw [hm]; exact hinv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
