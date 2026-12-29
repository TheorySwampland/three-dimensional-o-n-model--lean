module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Sum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Resolve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement.Threshold

/-! Differentiate one posterior step inside any bounded formal reading. The
derivative is the sum over the lattice of the errors made by splitting off one
centered insertion, and these errors decay faster than any power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Letter.Period (packetResponse packetResponse_embed packetCovariance_hasSum covarianceSeries
  covarianceSeries_term partialTransfer partialTransfer_embed seriesPartial packetGradient packetTangent
  packet_stationary_response)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer)
open Meet.Reading.Orbit.Moment (size size_nonneg)
open Pair (splitError)
open Band.Path (reportDivisor reportIndex report_gap)

/-- A formal reading whose evaluations are bounded by finitely many moments. -/
def Bounded (H : Test →ₗ[R] R) : Prop := ∀ L : Dual ℝ B, ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ),
  ∀ x : Test, |L (a.eval M (H x))| ≤ C*amount v M k p x

open Product (groupedSeries)

variable {a M}

theorem functional_hasSum {H : Test →ₗ[R] R} (hH : Bounded a M H) {t : Site → Test} {Y : Test}
    (h : ∀ d, HasSum (fun u => (term d (t u)).val) (term d Y).val)
    (hs : ∀ d (k p : ℕ), 2 ≤ p → Summable fun u => size v.fixed k p (term d (t u)).val)
    (L : Dual ℝ B) : HasSum (fun u => L (a.eval M (H (t u)))) (L (a.eval M (H Y))) := by
  obtain ⟨k,p,hp,C,hC,hb⟩ := hH L
  let E (F : Finset Site) := ∑ d ∈ Jet.box (Fin r) M,
    (∑' u, size v.fixed k p (term d (t u)).val - ∑ u ∈ F, size v.fixed k p (term d (t u)).val)
  have hE : Tendsto (fun F => C*E F) atTop (𝓝 0) := by
    have h₁ : Tendsto E atTop (𝓝 (∑ d ∈ Jet.box (Fin r) M, (0:ℝ))) :=
      tendsto_finsetSum _ fun d _ => by
        have h₂ := (hs d k p hp).hasSum.const_sub (∑' u, size v.fixed k p (term d (t u)).val)
        rwa [sub_self] at h₂
    rw [sum_const_zero] at h₁
    simpa only [mul_zero] using h₁.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) hE)
  rw [norm_sub_rev,← map_sum,← map_sum,← map_sum,← map_sub,← map_sub,← map_sub,Real.norm_eq_abs]
  refine (hb _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) hC)
  rw [map_sub,map_sum]
  exact size_partial (h d) (hs d) k hp F

theorem transfer_hasSum (w : Letter.Period.Neutral s) {ν : Collision.State} {S₀ : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ p) (he : Outer v) {H : Test →ₗ[R] R} (hH : Bounded a M H)
    (i : Fin r) (L : Dual ℝ B) (x : Test) :
    HasSum (fun u => L (a.eval M (H (splitError s x (w.centered i) u))))
      (L (a.eval M (H (partialTransfer i (posterior s) x)))) := by
  let z : Test := linear (v.U.I v.fixed) (w.column i)
  let J (u : Site) : Test →ₗ[R] R := H.comp (Pair.defect s (w.centered i) u)
  have hJ (u : Site) (x : Test) : J u x = H (splitError s x (w.centered i) u) :=
    congrArg H (Pair.defect_apply s x (w.centered i) u)
  have h := extend_hasSum a M (J := J) (K := H.comp (partialTransfer i (posterior s))) ?_ L x
  · simpa only [hJ,LinearMap.comp_apply] using h
  intro L f
  have hr : Product.Agrees a M (partialTransfer i (posterior s) (embed f))
      (packetResponse s (w.column i) (embed f)) := by
    intro J
    have hTf : posterior s (embed f) = ofFn (fun c => s.dynamics.T s.dynamics.potential c f) := by
      apply Series.ext
      intro d
      rw [posterior,lift_embed,term_ofFn]
    rw [packetResponse_embed,partialTransfer_embed,hTf]
    exact (packet_stationary_response s a M i (w.column i)
      (fun L => (w.gradient a M hν hS hp hQ he i L).symm) (.inl rfl)
      (s.dynamics.posterior s.dynamics.potential s.dynamics.initial) f J).symm
  simp only [hJ,split_centered,LinearMap.comp_apply,hr.scalar H,packetResponse_embed,Pair.split_one]
  refine functional_hasSum hH (fun d => packetCovariance_hasSum s f z d) (fun d k p hp => ?_) L
  simp only [covarianceSeries_term]
  refine Summable.of_nonneg_of_le (fun _ => size_nonneg ..)
    (fun u => Band.Path.size_sum _ _ k hp) (summable_sum fun c _ => ?_)
  exact (Meet.Reading.Orbit.Insertion.Variation.absolute (h₀ := s.dynamics.initial) v.screen v.homogeneous
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches f _ _).1 k p hp

/-- The splitting error of two tests at any distance, with arbitrary decay. -/
theorem split_decay (s : Setup v r) (M k : ℕ) {j : ℕ} (hj : 2 ≤ j) {θ : ℝ} (hθ : 0 < θ) :
    ∃ l j' : ℕ, 2 ≤ j' ∧ ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ u : Site, b^n ≤ ‖u‖ → ∀ x y : Test,
      amount v M k j (splitError s x y u) ≤ C*θ^n*(amount v M l j' x*amount v M l j' y) := by
  have hb : (2:ℝ) < b := v.wide
  obtain ⟨w₀,hw⟩ := Product.common_decay m (one_lt_two.trans hb) hθ
  obtain ⟨l,j',hj',C,hC,he⟩ := Product.splitError_amount s [()] (List.nodup_singleton ()) 1 M k j w₀ hj
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp he
  let D := (Jet.box (Fin r) M).sup Finsupp.degree
  have hm : 1 ≤ m := by
    have h : 2 < width m := by exact_mod_cast hb
    unfold width at h
    omega
  obtain ⟨N,_,hn⟩ := report_gap hm m D j₀
  refine ⟨l,j',hj',C*(reportDivisor m D:ℝ)^w₀,by positivity,N,fun n hn' u hu x y => ?_⟩
  have hl := hn n hn'
  have hx := hj₀ (reportIndex m m D n) (Band.Path.reportIndex_ge hl) x (fun _ => y) (fun _ => u) ?_ ?_
  · have hs : Product.splitError s [()] x (fun _ => y) (fun _ => u) = splitError s x y u := by
      have hg : groupedSeries s [()] (fun _ => y) (fun _ => u) = linear (S u) y :=
        LocalTest.blend_unit _ v.estimates
      rw [Product.splitError,hg,splitError]
    rw [hs,List.map_singleton,List.prod_singleton] at hx
    refine hx.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (amount_nonneg ..) (amount_nonneg ..)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw D n) hC
  · intro _ _ _ _
    rw [Nat.cast_one,one_mul]
  · intro d hd _ _
    have hh := Product.divisor_mono m (le_sup (f := Finsupp.degree) hd)
    have hc : reportDivisor m d.degree*(j₀+1) ≤ (width m)^n := (Nat.mul_le_mul_right _ hh).trans hl
    have hr : reportIndex m m D n ≤ reportIndex m m d.degree n :=
      Nat.div_le_div_left hh (by unfold reportDivisor; positivity)
    exact ((Nat.cast_le.mpr (Product.threshold_mono m 1 d.degree hr)).trans_lt
      (Band.Path.threshold_lt hc)).trans_le ((half_le_self (by positivity)).trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
