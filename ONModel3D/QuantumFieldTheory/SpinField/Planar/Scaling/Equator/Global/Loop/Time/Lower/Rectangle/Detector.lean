module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Retreat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Rail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The packed rectangle measurements compare the loss from the flat
opposite rail to the actual signed schedule's charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Set Filter
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse.Short (Boosts ExteriorBound)
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open Window.Pulse
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {C : ℝ} {G : ℝ → ℝ}

private theorem pair_upper {a L : ℝ} (ha : a = 2) (i : Rail.Pair L) :
    (Scale.pair ha i).val.upper = i.val.upper := by subst a; rfl

private theorem pair_lower {a L : ℝ} (ha : a = 2) (i : Rail.Pair L) :
    (Scale.pair ha i).val.lower = i.val.lower := by subst a; rfl

theorem physical_detector (s : RailSchedule N Ω 1) (vac : Vacuum Ω) (hq : Scale.Quote s vac G)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (hb : Boosts Ω N) (hC : 0 ≤ C) (he : ExteriorBound Ω (planeNet N) C) :
    Line.Detector (probes Ω (planeNet N)) (Scale.ledger s vac hq) 0 := by
  intro D hD K hK
  refine ⟨C*(1+K+6*D),(eventually_ge_atTop 1).mono ?_⟩
  intro d hd v hv L u hu n hn x hplace
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hD' : 0 < D := zero_lt_one.trans_le hD
  let f := Rail.flat u.val.length
  let a := Scale.pair (mul_one 2) u
  let b := Scale.pair (mul_one 2) f
  let r := (s.windows L).family vac
  have hab : a ≤ b := Scale.pair_mono (mul_one 2) hu
  choose F P hF hP hFU hPL hread using fun j => probes_at vac.unit hr hv (x j)
  have hUpper (i : ℕ) (hi : i < m+1) : F i ≤ r.upper b := by
    have h := hFU i
    rw [planeNet_open N (isOpen_lineBox _ _ _ _)] at h
    change F i ≤ N.alg b.val.upper
    rw [pair_upper (mul_one 2) f]
    exact h.trans (N.mono (hplace.upper i hi))
  have hLower (i : ℕ) (hi : i < m+1) : P i ≤ r.lower b := by
    have h := hPL i
    rw [planeNet_open N (isOpen_lineBox _ _ _ _)] at h
    change P i ≤ N.alg b.val.lower
    rw [pair_lower (mul_one 2) f]
    exact h.trans (N.mono (hplace.lower i hi))
  have hFF (i j : ℕ) (hi : i < m+1) (hj : j < i) : Apart (F j) (F i) := by
    have hgap := hplace.spacing i hi j hj
    have hgap' := Line.gap_pos hD' hd'
    have hsep : Disjoint (lineBox (x j) (-D) (K*d) D) (lineBox (x i) (-D) (K*d) D) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      linarith only [(show z.re < x j+K*d from hz.2.1),(show x i < z.re from hz'.1),hgap,hgap']
    exact (hm.locality hsep).mono (hFU j) (hFU i)
  let B := r.lower b
  let A := r.lower a
  have hBF (i : ℕ) (hi : i < m+1) : Apart B (F i) :=
    (r.apart b).symm.mono le_rfl (hUpper i hi)
  have hAF (i : ℕ) (hi : i < m+1) : Apart A (F i) :=
    (hBF i hi).mono (r.lower_mono hab) le_rfl
  have hA (i : ℕ) : A ≤ N.alg (earlierSupport u D (K*d) x i) := by
    change N.alg a.val.lower ≤ _
    rw [pair_lower (mul_one 2) u]
    exact N.mono Set.subset_union_left
  have hprev (i j : ℕ) (hj : j < i) : F j ≤ N.alg (earlierSupport u D (K*d) x i) := by
    have h := hFU j
    rw [planeNet_open N (isOpen_lineBox _ _ _ _)] at h
    refine h.trans (N.mono fun p hp => Set.mem_union_right _ ?_)
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hp⟩⟩
  have hcost : prefixInfo Ω F B (m+1) - prefixInfo Ω F A (m+1) ≤
      (Scale.ledger s vac hq).cost u f := by
    have hfactor := prefix_factor vac.unit hF (n := m)
      (fun i hi j hj => hFF i j (Nat.lt_succ_of_le hi) hj)
    have hsub : joinedPrefix F m ≤ r.upper b :=
      prefix_le fun i hi => hUpper i (Nat.lt_succ_of_le hi)
    have h : change Ω (joinedPrefix F m) A B ≤ railCharge Ω r.cap (r.upper a) (r.upper b) A B :=
      (change_le hfactor (hsub.trans (le_join_left _ r.cap)) Ω A B).trans le_add_self
    exact (ENNReal.ofReal_le_iff_le_toReal (r.finite hab)).mp h
  refine ⟨prefixInfo Ω F B,prefixInfo Ω F A,nextInfo Ω F B,nextInfo Ω F A,
    previousInfo Ω F,rfl,rfl,hcost,?_⟩
  intro i hi
  have hchainF := prefix_chain vac.unit vac.finite hF (i := i)
    (fun j hj k hk => hFF j k (hj.trans_lt hi) hk) (fun j hj => hBF j (hj.trans_lt hi))
  have hchainA := prefix_chain vac.unit vac.finite hF (i := i)
    (fun j hj k hk => hFF j k (hj.trans_lt hi) hk) (fun j hj => hAF j (hj.trans_lt hi))
  refine ⟨hchainF,hchainA,?_,?_⟩
  · cases i with
    | zero => exact (hread 0).trans ((hF 0).mutual_mono vac.unit (hLower 0 hi) (hBF 0 hi).symm)
    | succ i =>
      have hp : Apart (joinedPrefix F i) (F (i+1)) :=
        prefix_le fun j hj => hFF (i+1) j hi (Nat.lt_succ_of_le hj)
      exact (hread (i+1)).trans ((hF (i+1)).mutual_mono vac.unit
        ((hLower (i+1) hi).trans (le_join_left _ _)) ((hBF (i+1) hi).join_left hp).symm)
  · simp only [Real.rpow_zero,mul_one]
    have hF' (i : ℕ) : F i ≤ N.alg (develop (lineBox (x i) (-D) (K*d) D)) := by
      simpa only [planeNet_open N (isOpen_lineBox _ _ _ _)] using hFU i
    cases i with
    | zero => exact retreat_loss vac.unit hm hb hC he hD' hK hd hi hplace (hF 0) (hF' 0) (hA 0)
    | succ i =>
      have hs : join A (joinedPrefix F i) ≤ N.alg (earlierSupport u D (K*d) x (i+1)) :=
        join_le.mpr ⟨hA (i+1),prefix_le (fun j hj => hprev (i+1) j (Nat.lt_succ_of_le hj))⟩
      exact retreat_loss vac.unit hm hb hC he hD' hK hd hi hplace (hF (i+1)) (hF' (i+1)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
