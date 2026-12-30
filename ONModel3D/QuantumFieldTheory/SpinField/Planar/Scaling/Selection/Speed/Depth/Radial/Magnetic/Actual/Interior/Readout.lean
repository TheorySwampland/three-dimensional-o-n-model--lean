module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Horizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The signed row gives the detector at every fixed translate.
The observation radius and time horizon are common to all translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian Filter Asymptotics
open Meet (PositiveScale depth)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History Readout offset offset_zero offset_room
  margin margin_pos growing charge_right shield depth_room Trends)

universe u

def Ready (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L k W : ℕ) : Prop :=
  ∀ {A I σ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Filter σ} {K S : σ → ℕ} {q : σ → ℕ → Letters A}
    {V : σ → ℕ → ∀ r, Word A r → ℝ} {G : ∀ s, ℕ → Reverse.Row A (S s)} {y B : σ → ℝ}
    {H : ∀ s, History I (q s)} {h : ∀ s j S z, 0 < entries (q s j) S z}
    {hh : ∀ s j, Homogeneous (q s j)}
    {m N L' a₀ a : ℕ} {d D P κ r c ε R : ℝ} {U : Channel (width m) A}
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ)
    (E : Detector A X) (hN : E.sites ⊆ box N) (hs : ∀ s, N ≤ S s),
    (0:Site) ∉ U.cell → 0 < m → ε ≤ η → 0 < d → 0 < D → 0 < R →
    r ∈ Set.Ioo (0:ℝ) 1 → 0 ≤ c → c ≤ -log r →
    PositiveScale F y → Tendsto K F atTop →
    (∀ᶠ s in F, 2*depth y W s ≤ K s ∧ exp (K s) ≤ 1+(S s:ℝ)) →
    (∀ᶠ s in F, (y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (c*((K s:ℝ)/2))) →
    (∀ᶠ s in F, (H s).Estimates (h s) k (3*K s+1) d D r (y s)) →
    (∀ᶠ s in F, (H s).Related (hh s) (V s) k (3*K s+1) d P (B s)) →
    (∀ᶠ s in F, P ≤ y s^(-(a₀:ℝ)) ∧ B s ≤ y s^(-(a₀:ℝ)) ∧
      ∀ j ≤ 2*K s, (H s).expense D r (y s) j ≤ y s^(-(a₀:ℝ))) →
    (∀ᶠ s in F, ∀ j ≤ 2*K s, Reverse.Cost (q s j) k a (y s)⁻¹ (G s j)) →
    (∀ᶠ s in F, ∀ j < 2*K s, Reverse.Cost (q s j) k a (R*y s^((3:ℝ)/2))
      (defect hc hκ (hq s) (G s) (V s) j)) →
    (∀ t : ℤ, ∀ᶠ s in F, ∃ (p : ℕ → Letters A) (b a : ℕ) (δ : ℝ),
      Interval ν hc κ ε (max L L') (depth y W s) b a δ p (fun j => q s (offset K t s+j))) →
    Readout F ν hc hκ hq E hN hs H K (depth y W) ε L'
      (fun s t => center E hN (hs s) (G s (offset K t s))) y

theorem prepare {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ W : ℕ, 1 ≤ W ∧ Ready.{u} ν η L k W := by
  obtain ⟨η,hη,L,h⟩ := estimate.{u} hν
  refine ⟨η,hη,L,fun k hk => ?_⟩
  obtain ⟨ω,hω,h⟩ := h k hk
  obtain ⟨W,hW⟩ := exists_nat_gt (8/(2*ω))
  have hW₀ : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.cast_pos.mp (lt_trans (by positivity) hW)))
  have hωW : 8 ≤ 2*ω*W := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hW).le
  refine ⟨W,hW₀,?_⟩
  intro A I σ _ _ _ _ _ X _ _ F K S q V G y B H hq₀ hh m N L' a₀ a d D P κ r c ε R U
    hc hκ hq E hN hs ho hm hε hd hD hR hr hg hg' hy hK hroom hsh he ha hcap hG hdef hwin
  have hm₁ := margin_pos hD hr.2
  obtain ⟨C,hC,H₀,hH₀,h⟩ := h d hd m a N a₀ (W+1) (by positivity)
    (2*margin D r) (by positivity) R hR
  have hT := growing hy hW₀
  have ht := hroom.mono fun _ h => h.1
  have hsize : ∀ᶠ s in F, exp (depth y W s) ≤ 1+(S s:ℝ) := by
    filter_upwards [hroom] with s hu
    exact (Real.exp_le_exp.mpr (Nat.cast_le.mpr (by have := hu.1; omega))).trans hu.2
  have hw := room (y := y) hT (by simpa only [one_mul] using depth_room hy (Nat.one_le_cast.mpr hW₀)) hsize N hH₀
  refine ⟨hT,(ht.and hw).mono fun _ h => ⟨h.1,h.2.1⟩,?_,?_⟩
  · intro t
    filter_upwards [hwin t] with s hu
    obtain ⟨p,b,a,δ,hp⟩ := hu
    exact ⟨p,b,a,δ,Feedback.interval_lower hp (le_max_right _ _)⟩
  intro t b hb
  refine IsBigO.of_bound (C*Sensor.weight E hN) ?_
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hy.upper_depth W,hw,hsize,hwin t,
    (offset_room hK ht t).2,hsh,he,ha,hcap,hG,hdef,hb,terminal hy hω hωW hR]
    with s hy hy' ht hw hsize hu hj hsh he ha hcap hG hdef hb hter
  obtain ⟨p,b',a',δ,hp⟩ := hu
  obtain ⟨hj₀,hj₁,_,hj₂,_⟩ := hj
  obtain ⟨hwt,hbase⟩ := hw
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _),mul_right_comm C]
  refine h hc hκ (hq s) (Feedback.interval_lower hp (le_max_left _ _)) (hs s) ho hm hε hy hy'
    ht hj₀ (by omega) (by omega) hsize hbase (H s) (b s) hb (hh s) (V s) (G s)
    (by positivity) hter (hG _ hj₂) (fun i hi => hdef _ (by omega)) ?_ E hN
  intro i hi
  exact he.modulo ha (by omega) hd hD hr (by omega) hcap.1 hcap.2.1 (hcap.2.2 _ (by omega))
    (charge_right hD hr hy hg' hg hsh _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
