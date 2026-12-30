module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Relay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A counterexample to the thin-column estimate would yield an
axial-unit realization. The line germ makes each of finitely many
separated pieces inexpensive. The corner estimate handles the gaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Recovery (location)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard (Flat spot Column)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint (low high low_ne_high middle middle_apart separated core)
open Faint
open scoped Topology

variable {η c C : ℝ}

theorem thin_of_corner (hg : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c)
    (hcorner : Corner) : Thin := by
  classical
  intro s ε hs hε
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ (β : Length.Band) (r : ℝ) (ω : Circle × ℂ) (P Q : Finset Site), (n:ℝ)+1 ≤ r ∧
      r * Thermal.m β ≤ 1 / ((n:ℝ)+1) ∧
      ω.2 ∈ UniqueCFT.Entropy.Sweep.cell ∧ Flat P ∧
      (∀ x ∈ P, spot ω x ∈ Column (1/((n:ℝ)+1)) r) ∧
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) ∧ ε < information β ∅ P Q := by
    intro n
    by_contra hn
    refine hcon ⟨1/((n:ℝ)+1),by positivity,1/((n:ℝ)+1),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop ((n:ℝ)+1)] with r hr β hm ω hω P Q hP hc hd
    by_contra hh
    exact hn ⟨β,r,ω,P,Q,hr,hm,hω,hP,hc,hd,not_le.mp hh⟩
  choose b r ω P Q hr hm hω hP hc hd hbig using hbad
  have hr₀ (n) : 0 < r n := lt_of_lt_of_le (by positivity) (hr n)
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono (fun n =>
    (le_add_of_nonneg_right zero_le_one).trans (hr n)) tendsto_natCast_atTop_atTop
  obtain ⟨c,_,φ,hφ,hcφ⟩ := isCompact_univ.tendsto_subseq fun n => Set.mem_univ (ω n).1
  let a₀ (n : ℕ) : Spacing := ⟨(r (φ n))⁻¹,inv_pos.mpr (hr₀ _)⟩
  have ha₀ : Vanishing a₀ := tendsto_inv_atTop_zero.comp (hrt.comp hφ.tendsto_atTop)
  let S : LatticeFamily := latticeField (fun _ => ⟨1,zero_lt_one⟩)
  have hS : IsRawField S := isLatticeField _
  have hm₀ : Tendsto (fun i => r i * Thermal.m (b i)) atTop (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (hr₀ _).le (m_nonneg (Length.in_band (b i).property)))
      hm tendsto_one_div_add_atTop_nhds_zero_nat
  have hmφ : Tendsto (fun i => (a₀ i).val⁻¹ * Thermal.m (b (φ i))) atTop (𝓝 0) := by
    refine (hm₀.comp hφ.tendsto_atTop).congr fun i => ?_
    simp only [a₀,Function.comp_apply,inv_inv]
  obtain ⟨k,μ,hk,h⟩ := extract hS hg hη hc₀ ha₀ hmφ
  let ψ (n : ℕ) := φ (k n)
  let a (n : ℕ) := a₀ (k n)
  have ha : Vanishing a := ha₀.comp hk.tendsto_atTop
  have hψ : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp hk.tendsto_atTop
  have har (n) : (a n).val = (r (ψ n))⁻¹ := rfl
  let p := low c
  let q := high c
  have hpq : p ≠ q := low_ne_high c
  have hnear : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop, ∀ x ∈ P (ψ n),
      ∃ y ∈ segment ℝ p q, dist (location (a n) x) y ≤ τ := by
    intro τ hτ
    have h₁ : Tendsto (fun n => 1/((ψ n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ
    have h₂ : Tendsto (fun n => ‖((ω (ψ n)).1:ℂ) - c‖) atTop (𝓝 0) := by
      have hh := (((show Continuous fun u : Circle => (u:ℂ) by fun_prop).tendsto c).comp (hcφ.comp hk.tendsto_atTop)).sub_const (c:ℂ)
      rw [sub_self] at hh
      simpa using hh.norm
    have h₃ := (h₁.add (h₂.const_mul 2)).add
      ((show Tendsto (fun n => (a n).val) atTop (𝓝 0) from ha).const_mul 2)
    simp only [mul_zero,add_zero] at h₃
    filter_upwards [h₃.eventually_lt_const hτ] with n hn x hx
    obtain ⟨y,hy,hxy⟩ := Equator.Arm.Opening.Guard.Faint.near (hω _) (hr₀ _) (har n) c (hP _ x hx) (hc _ x hx)
    exact ⟨y,hy,hxy.trans hn.le⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (‖q - p‖/s)
  have hN' : (0:ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hs.le) hN
  have hN₀ : 0 < N := by exact_mod_cast hN'
  obtain ⟨R,τ,hR,hR',hτ,hgaps⟩ := gaps hcorner hpq hN₀ hs (half_pos hε)
  let L := ‖q - p‖/(2*N)
  have hL : ‖q - p‖/N = 2*L := by
    unfold L
    field_simp
  have hLs : 2*L < s := by
    rw [← hL,div_lt_iff₀ hN',mul_comm]
    exact (div_lt_iff₀ hs).mp hN
  let D (i : ℕ) := Metric.ball (middle p q N i) R
  let E (i : ℕ) : Set (Point 2) := {y | L < dist y (middle p q N i)}
  let A (n i : ℕ) := (P (ψ n)).filter fun x => location (a n) x ∈ D i
  let B (n i : ℕ) := (Q (ψ n) ∪ (Finset.range i).biUnion (A n)).filter fun x =>
    location (a n) x ∈ E i
  have hE (i) : Disjoint (closure (D i)) (closure (E i)) := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have h₁ := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy)
    have h₂ : L ≤ dist y (middle p q N i) := closure_minimal
      (s := E i) (t := {y | L ≤ dist y (middle p q N i)}) (fun y (hx : L < dist y (middle p q N i)) => hx.le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const)) hy'
    exact (hR'.trans_le h₂).not_ge h₁
  have hone (i : ℕ) : ∀ᶠ n in atTop, information (b (ψ n)) ∅ (A n i) (B n i) ≤ ε/(4*N) :=
    single hcorner hS h hpq (hrt.comp hψ) har hR (hE i)
      (fun n x hx => hP _ x (Finset.mem_filter.mp hx).1)
      (fun n x hx => (Finset.mem_filter.mp hx).2)
      (fun τ hτ => (hnear τ hτ).mono fun n hn x hx => hn x (Finset.mem_filter.mp hx).1)
      (fun n x hx => (Finset.mem_filter.mp hx).2) (by positivity)
  have hall := (Finset.range N).eventually_all.mpr fun i _ => hone i
  obtain ⟨n,⟨hn₁,hn₂⟩,hn₃⟩ :=
    ((hall.and (hnear τ hτ)).and (hgaps.along (hrt.comp hψ) (b := b ∘ ψ) (hm₀.comp hψ))).exists
  have h₁ := hn₃ (a n) (P (ψ n)) (Q (ψ n)) (har n) (hP _) hn₂ (hd _)
  have hcore : core p q N R (a n) (P (ψ n)) = (Finset.range N).biUnion (A n) := by
    ext x
    simp only [core,A,D,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_range]
    exact ⟨fun ⟨hx,i,hi,h⟩ => ⟨i,hi,hx,h⟩,fun ⟨i,hi,hx,h⟩ => ⟨hx,i,hi,h⟩⟩
  have hdis : ∀ i < N, ∀ k < i, Disjoint (A n i) (A n k) := fun i _ k hk =>
    Finset.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp (separated hN₀ hR' hk.ne')
      (subset_closure (Finset.mem_filter.mp hx).2) (subset_closure (Finset.mem_filter.mp hx').2)
  have h₂ := pieces (b (ψ n)) (A n) N (Q (ψ n)) hdis
  have hterm (i : ℕ) (hi : i ∈ Finset.range N) :
      information (b (ψ n)) ∅ (A n i) (Q (ψ n) ∪ (Finset.range i).biUnion (A n)) ≤ ε/(4*N) := by
    rcases (A n i).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,Shift.cmi_empty]
      positivity
    refine le_of_eq_of_le ?_ (hn₁ i hi)
    congr 1
    refine (Finset.filter_true_of_mem fun y hy => ?_).symm
    change L < dist (location (a n) y) (middle p q N i)
    obtain ⟨hx,hxD⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp hy with hy|hy
    · have h₃ := hd _ x hx y hy
      have h₄ : s ≤ dist (location (a n) x) (location (a n) y) := by
        rw [Recovery.Block.Unit.distance,har,inv_mul_eq_div]
        exact (le_div_iff₀ (hr₀ _)).mpr h₃
      have h₅ := dist_triangle_right (location (a n) x) (location (a n) y) (middle p q N i)
      have h₆ := Metric.mem_ball.mp hxD
      have h₇ : R < L := hR'
      linarith only [h₄,h₅,h₆,h₇,hLs]
    obtain ⟨k,hk,hy⟩ := Finset.mem_biUnion.mp hy
    have h₃ := middle_apart (p := p) (q := q) hN₀ (Finset.mem_range.mp hk).ne
    rw [hL] at h₃
    have h₄ := Metric.mem_ball.mp (Finset.mem_filter.mp hy).2
    have h₅ := dist_triangle_left (middle p q N k) (middle p q N i) (location (a n) y)
    have h₇ : R < L := hR'
    linarith only [h₃,h₄,h₅,h₇]
  have h₃ := h₂.trans (Finset.sum_le_card_nsmul _ _ _ hterm)
  rw [Finset.card_range,nsmul_eq_mul,show (N:ℝ)*(ε/(4*N)) = ε/4 by field_simp] at h₃
  rw [hcore,Function.comp_apply] at h₁
  linarith only [h₁,h₃,hbig (ψ n),hε]

theorem thin (htw : Current.BoundedTwist) : Thin := by
  obtain ⟨η,hη,c,hc,C,_,hg⟩ := Length.Remote.growth htw
  exact thin_of_corner hg hη hc (corner htw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
