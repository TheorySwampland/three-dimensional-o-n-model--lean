module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Fix the price and the exponents before choosing a stationary law
or a sequence of finite readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

section

theorem price (m a : ℕ) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < d) (hD : 0 < D) (he : 0 ≤ e) :
    ∃ α > (0:ℝ), ∃ P > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {p : Letters A} {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
      {x : Base β K p} {Z : Hilbert p} {G : ℕ → Hilbert p},
      Band x k a c C → Sequence x k d D e Z G →
      ∀ i : ℕ, Slim x.strict k α (P*exp (-(α*i))) (delta G i) := by
  obtain ⟨H,hH,N,hN⟩ := cut m a hc hC hd
  have ht := amplitude_pos d e hD
  have hb := pace_pos hc hd
  have hb' := half_pos hb
  obtain ⟨B,hB,h₀⟩ := many_terms (mul_nonneg hH.le ht.le) hb
  obtain ⟨α,hα,ha,ha',hs⟩ := separates hb' (lt_min hd hc) he
  obtain ⟨P,hP,hp⟩ := root_bound hα
  have hd' : 0 < D*(exp e+1) := by positivity
  refine ⟨α,hα,_,jointCost_pos hC.le hP.le hB hd'.le hD.le,?_⟩
  intro A _ _ _ _ p β K x Z G g h i
  obtain ⟨W,hw,hm⟩ := g.high.propagated hN hH.le ht.le hd hk h.admitted
    (h.impulse_bound hk hD.le) (F := delta G) rfl (impulse_step x G) h₀ i
  refine g.detect hk hc hC.le hd he hb' hB hd'.le hD.le hα ha ha' hs hp
    (slim_lower (h.growth hk i) (by omega) (by omega)) hw hm ?_
  have ht' : pace c d/2 ≤ d := (half_le_self hb.le).trans (min_le_right _ _)
  exact (h.measured i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)))) hD.le)

end

/-! Pass the recurrence, centering and finite group symmetry to
the Hilbert limit of the same local columns. -/

section

variable {x : Base β K p}

variable {G : ℕ → Hilbert p}

omit [Nonempty A] in
theorem admitted_limit (h : ∀ i, Admitted x (G i)) (ht : Tendsto G atTop (𝓝 V)) :
    Admitted x V := by
  constructor
  · have hu := (x.mean.continuous.tendsto V).comp ht
    have he : x.mean ∘ G = fun _ => 0 := funext fun i => (h i).centered
    rw [he] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds
  have hu := (x.project.continuous.tendsto V).comp ht
  rw [show x.project ∘ G = G from funext fun i => (h i).invariant] at hu
  exact tendsto_nhds_unique hu ht

theorem Sequence.fixed_limit (h : Sequence x k d D e Z G) (hk : 2 ≤ k)
    (hd : 0 < d) (ht : Tendsto G atTop (𝓝 V)) : V = x.step V + Z := by
  have h₀ := norm_decay hd (by omega : 2 ≤ 4*k) (D := D)
    (F := error x Z G) (fun i => (h.update i).whole)
  have hu := ((ht.comp (tendsto_add_atTop_nat 1)).sub
    ((x.step.continuous.tendsto _).comp ht)).sub_const Z
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp (tendsto_nhds_unique hu h₀))

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sum_deltas (G : ℕ → Hilbert p) (n : ℕ) :
    ∑ i ∈ range n, delta G i = G n - G 0 :=
  sum_range_sub G n

omit [Nonempty A] in
theorem combine_deltas (hk : 2 ≤ k) (hb : 0 < b) (hB : 0 ≤ B)
    (h₀ : Slim x.strict k d D (G 0))
    (h : ∀ i : ℕ, Slim x.strict k b (B*exp (-(b*i))) (delta G i)) :
    ∃ V, Tendsto G atTop (𝓝 V) ∧ Slim x.strict k (min d b) (D+seriesCost b B) V ∧
      ∀ n : ℕ, Slim x.strict k b (seriesCost b B*exp (-(b*n))) (V-G n) := by
  obtain ⟨Y,hy,hs,hr⟩ := series_slim hk hb hB h
  refine ⟨G 0 + Y,?_,(h₀.mono (min_le_left _ _) le_rfl).add (by omega)
    (hs.mono (min_le_right _ _) le_rfl),fun n => ?_⟩
  · exact (hy.tendsto_sum_nat.const_add (G 0)).congr fun n => by rw [sum_deltas]; abel
  have ht := hr n
  rw [sum_deltas,show Y-(G n-G 0) = G 0+Y-G n by abel] at ht
  exact ht

end

/-! Simultaneous convergence in the prescribed moment and in all
spatial tails. The parameters of the trial remain unchanged. -/

section

variable {x : Base β K p}

variable {G : ℕ → Hilbert p}

structure Solution (x : Base β K p) (k : ℕ) (d D : ℝ) (Z : Hilbert p)
    (G : ℕ → Hilbert p) (V : Hilbert p) : Prop where
  admitted : Admitted x V
  fixed : V = x.step V + Z
  tends : Tendsto G atTop (𝓝 V)
  limit : Slim x.strict k d D V
  error : ∀ i : ℕ, Slim x.strict k d (D*exp (-(d*i))) (V-G i)

theorem solve (m a : ℕ) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 < C)
    (hd : 0 < d) (hD : 0 < D) (he : 0 ≤ e) :
    ∃ b > (0:ℝ), ∃ B > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {p : Letters A} {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
      {x : Base β K p} {Z : Hilbert p} {G : ℕ → Hilbert p},
      Band x k a c C → Sequence x k d D e Z G → ∃ V, Solution x k b B Z G V := by
  obtain ⟨α,hα,P,hP,ht⟩ := price m a hk hc hC hd hD he
  have h₀ := seriesCost_nonneg hα hP.le
  refine ⟨min d α,lt_min hd hα,D+seriesCost α P,add_pos_of_pos_of_nonneg hD h₀,?_⟩
  intro A _ _ _ _ p β K x Z G g h
  have h₁ := slim_lower (h.crude 0) (by omega) (by omega : k ≤ 4*k)
  simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at h₁
  obtain ⟨V,hv,hs,hr⟩ := combine_deltas (x := x) (G := G) hk hα hP.le h₁ (ht g h)
  refine ⟨V,admitted_limit h.admissible hv,h.fixed_limit hk hd hv,hv,hs,fun i => ?_⟩
  exact (hr i).mono (min_le_right _ _) (mul_le_mul (le_add_of_nonneg_left hD.le)
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Nat.cast_nonneg i)))) (Real.exp_pos _).le (add_nonneg hD.le h₀))

theorem Solution.uniform (h : Solution x k d D Z G V) (hk : 1 ≤ k)
    (hd : 0 < d) (i : ℕ) : Slim x.strict k d (2*D) (G i) := by
  have hc := (h.error i).mono le_rfl (mul_le_of_le_one_right h.limit.nonneg
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hs := h.limit.add hk (hc.neg hk)
  rw [← sub_eq_add_neg,sub_sub_cancel,← two_mul] at hs
  exact hs

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
