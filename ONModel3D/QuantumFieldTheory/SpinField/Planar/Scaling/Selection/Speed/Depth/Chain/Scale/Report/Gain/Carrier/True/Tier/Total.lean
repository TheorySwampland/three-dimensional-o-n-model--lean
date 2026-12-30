module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Glide
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total cost of moving exponentially small slim vectors back to
the origin: a constant and three unit shift differences of slim
vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Real (exp)
open StatisticalMechanics.ExternalField (length)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {d D D' : ℝ} {V W : Hilbert p}

/-- A constant and a unit shift difference in every direction. -/
def Glides (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (k : ℕ) (d D : ℝ) (V : Hilbert p) : Prop :=
  ∃ (c : ℝ) (B : Fin 3 → Hilbert p), (∀ j, Slim hp k d D (B j)) ∧
    V = c • (Hilbert.tests p).one + ∑ j, (translate hh (Pi.single j 1) (B j) - B j)

theorem Glides.mono {hh : Homogeneous p} (h : Glides hh hp k d D V) {d' : ℝ} (hd : d' ≤ d) (hD : D ≤ D') :
    Glides hh hp k d' D' V := by
  obtain ⟨c,B,hB,he⟩ := h
  exact ⟨c,B,fun j => (hB j).mono hd hD,he⟩

theorem Glides.add {hh : Homogeneous p} (hk : 1 ≤ k) (hV : Glides hh hp k d D V) (hW : Glides hh hp k d D' W) :
    Glides hh hp k d (D+D') (V+W) := by
  obtain ⟨c,B,hB,he⟩ := hV
  obtain ⟨c',B',hB',he'⟩ := hW
  refine ⟨c+c',fun j => B j + B' j,fun j => (hB j).add hk (hB' j),?_⟩
  rw [he,he',add_smul,add_add_add_comm,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [map_add,add_sub_add_comm]

theorem length_nat (v : Site) : length v = ((∑ i, (v i).natAbs : ℕ):ℝ) := by
  rw [length]
  push_cast
  exact sum_congr rfl fun i _ => by rw [Nat.cast_natAbs,Int.cast_abs]

private theorem path_mem {v : Site} {j : Fin 3} {i : ℕ} (hi : i < (v j).toNat) :
    turnAt v j + Pi.single j (i:ℤ) ∈ box (∑ i, (v i).natAbs) := by
  have hn (l : Fin 3) : (v l).natAbs ≤ ∑ i, (v i).natAbs :=
    single_le_sum (f := fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ l)
  simp only [box,Fintype.mem_piFinset,mem_Icc]
  intro l
  have h := hn l
  rcases lt_trichotomy l j with hl | rfl | hl
  · rw [Pi.add_apply,Pi.single_eq_of_ne hl.ne,turnAt,ite_eq_left hl]
    omega
  · rw [Pi.add_apply,Pi.single_eq_same,turnAt,ite_eq_right (lt_irrefl _)]
    omega
  · rw [Pi.add_apply,Pi.single_eq_of_ne hl.ne',turnAt,ite_eq_right (not_lt.mpr hl.le)]
    omega

theorem glide {c d : ℝ} (hd : 0 < d) (hdc : 2*d ≤ c) : ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
      {hp : ∀ S x, 0 < entries p S x} {k : ℕ} (hh : Homogeneous p), 2 ≤ k → ∀ {E : ℝ} {X : Site → Hilbert p},
      (∀ v, Slim hp k d (E*exp (-(c*length v))) (X v)) → (∀ v, (∃ j, v j < 0) → X v = 0) →
      ∃ B : Fin 3 → Hilbert p, (∀ j, Slim hp k d (C*E) (B j)) ∧
        HasSum (fun v => translate hh v (X v) - X v) (∑ j, (translate hh (Pi.single j 1) (B j) - B j)) := by
  have hc : 0 < c := by linarith only [hd,hdc]
  let q := (1-exp (-d))⁻¹
  have hq : 0 < q := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hd])))
  let g (v : Site) := exp (-(c/4*length v))
  have hg : Summable g := QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit.summable_exp_length (by positivity)
  have hS : 0 ≤ ∑' v, g v := tsum_nonneg fun v => (Real.exp_pos _).le
  refine ⟨2*q*(4/c)*(∑' v, g v + 1),by positivity,?_⟩
  intro A _ _ _ p hp k hh hk E X hX h₀
  have hk' : 1 ≤ k := by omega
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left (hX 0).nonneg (Real.exp_pos _)
  have ha (j : Fin 3) (v : Site) : Slim hp k d (2*q*(4/c)*E*g v) (along hh X j v) := by
    let n := ∑ i, (v i).natAbs
    have hn : length v = (n:ℝ) := length_nat v
    have h₁ := Slim.sum (d := d) hk' (range (v j).toNat) fun i hi =>
      (hX v).translate hh hk hd (path_mem (mem_range.mp hi))
    refine h₁.mono le_rfl ?_
    have h₂ : ((v j).toNat:ℝ) ≤ n := by
      have : (v j).natAbs ≤ n := single_le_sum (f := fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact_mod_cast (show (v j).toNat ≤ n by omega)
    have h₃ : (n:ℝ) ≤ 4/c*exp (c/4*n) := by
      have := Real.add_one_le_exp (c/4*n)
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      linarith only [this]
    have h₄ : exp (d*n)*exp (-(c*n)) ≤ exp (-(c/2*n)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg (α := ℝ) n)
      linarith only [this]
    have h₅ : exp (c/4*n)*exp (-(c/2*n)) = exp (-(c/4*n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [sum_const,card_range,nsmul_eq_mul]
    simp only [g,hn]
    calc
      _ = ((v j).toNat:ℝ)*(2*q*E*(exp (d*n)*exp (-(c*n)))) := by simp only [q,n]; ring
      _ ≤ (4/c*exp (c/4*n))*(2*q*E*exp (-(c/2*n))) := by
        refine mul_le_mul (h₂.trans h₃) (mul_le_mul_of_nonneg_left h₄ (by positivity)) (by positivity) (by positivity)
      _ = 2*q*(4/c)*E*(exp (c/4*n)*exp (-(c/2*n))) := by ring
      _ = _ := by rw [h₅]
  have hs (j : Fin 3) : Summable (along hh X j) := by
    refine Summable.of_norm_bounded (hg.mul_left (2*q*(4/c)*E)) fun v => ?_
    exact (Meet.Reading.Orbit.Moment.two_le hk (ha j v).whole.1).trans (ha j v).whole.2
  refine ⟨fun j => ∑' v, along hh X j v,fun j => ?_,?_⟩
  · refine (Slim.series hk' (hs j).hasSum (hg.mul_left _) (ha j)).mono le_rfl ?_
    rw [tsum_mul_left]
    have : 0 ≤ 2*q*(4/c)*E := by positivity
    linarith only [this]
  · have h₁ := hasSum_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
      ((translate hh (Pi.single j 1)).hasSum (hs j).hasSum).sub (hs j).hasSum
    exact h₁.congr_fun fun v => (along_sum hh (h₀ v)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
