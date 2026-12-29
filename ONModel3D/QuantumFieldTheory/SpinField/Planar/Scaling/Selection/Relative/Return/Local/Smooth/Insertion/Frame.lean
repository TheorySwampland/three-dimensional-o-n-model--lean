module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Power

/-! A normalized label is determined by its readings at its own energy. Hence the
frames at different cutoffs give the same labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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

variable {T : ℝ}

private theorem amount_zero_agrees {x : Test} (h : amount v M 0 2 (Product.representative a M x) = 0) :
    Product.Agrees a M x 0 := by
  have ht (c) (hc : c ∈ Jet.box (Fin r) M) : term c (Product.representative a M x) = 0 := by
    have h₁ := (sum_eq_zero_iff_of_nonneg fun c _ => Meet.Reading.Orbit.Moment.size_nonneg ..).mp h c hc
    apply Subtype.ext
    exact norm_le_zero_iff.mp ((Letter.Center.Test.norm_le _).trans h₁.le)
  intro J
  rw [← Product.representative_agrees a M x J,map_zero,map_zero,
    UniqueCFT.Rigidity.Arc.read_box (a.eval M) (a.eval_tail M)]
  refine sum_eq_zero fun c hc => ?_
  rw [evaluate_coeff,ht c hc,map_zero,map_zero,zero_mul]

/-- A coherent sequence without any low reading vanishes. -/
theorem pure_zero (h : Available s) {x : ℕ → Test} (hx : ∀ n, posterior s (x (n+1)) = x n)
    {G : ℕ} (hg : ∀ k p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ n, amount v M k p (x n) ≤ C*(b^G)^n)
    (hz : ∀ {T : ℝ} (V : Spectrum s T) (e : ℝ) (i : Band.EnergyIndex v T e) (n : ℕ),
      V.entry a M i (x n) = 0) (k : ℕ) : Product.Agrees a M (x k) 0 := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  have hm : 1 ≤ m := by
    have h₂ : 2 < width m := by exact_mod_cast v.wide
    unfold width at h₂
    omega
  let T := max (3:ℝ) (G+1)
  obtain ⟨V⟩ := h.2 T (le_max_left ..)
  obtain ⟨N,l,q,hq,C₁,hC₁,hpath⟩ := Product.pathInput_bound V a M h.1 (γ := T) le_rfl 2 0 (le_refl 2)
  obtain ⟨C₂,hC₂,h₂⟩ := hg l q hq
  have hp (n : ℕ) : ((posterior s)^n) (x (k+n)) = x k := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,← add_assoc,hx,ih]
  let θ := b^(-T)*b^G
  have hθ : 0 ≤ θ := by positivity
  have hθ₁ : ‖θ‖ < 1 := by
    rw [Real.norm_of_nonneg hθ]
    dsimp only [θ]
    rw [← Real.rpow_natCast b G,← Real.rpow_add hb₀]
    refine Real.rpow_lt_one_of_one_lt_of_neg hb ?_
    have : (G:ℝ)+1 ≤ T := le_max_right ..
    linarith
  have hbound (n : ℕ) : amount v M 0 2 (Product.representative a M (x k)) ≤
      C₁*C₂*(b^G)^k*((n+1:ℕ):ℝ)^N*θ^n := by
    have h₁ := (le_add_of_nonneg_left (amount_nonneg ..)).trans (hpath 0 n (x (k+n))
      (Product.ready_origin hm n) fun e _ i => hz V e i (k+n))
    rw [Product.walk_origin,hp] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ (k+n)) hC₁)
      (pathRate_nonneg ..)).trans_eq ?_)
    rw [pathRate,mul_pow,pow_add]
    push_cast
    ring
  have ht : Tendsto (fun n : ℕ => C₁*C₂*(b^G)^k*((n+1:ℕ):ℝ)^N*θ^n) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => (n:ℝ)^N*θ^n) atTop (𝓝 0) :=
      (summable_pow_mul_geometric_of_norm_lt_one N hθ₁).tendsto_atTop_zero
    have hz' : θ ≠ 0 := by positivity
    have h₃ := ((tendsto_add_atTop_iff_nat 1).mpr h₁).const_mul (C₁*C₂*(b^G)^k*θ⁻¹)
    rw [mul_zero] at h₃
    refine h₃.congr fun n => ?_
    rw [pow_succ]
    field_simp
  exact amount_zero_agrees a M (le_antisymm (ge_of_tendsto' ht hbound) (amount_nonneg ..))

theorem entry_distinct {T e : ℝ} (V : Spectrum s T) (P : Label s) (h : e ≠ P.energy)
    (i : Band.EnergyIndex v T e) (n : ℕ) : V.entry a M i (P.input n) = 0 := by
  change a.eval M ((V.dual e).row i ((C ((b^P.energy)^n) : R) •
    P.frame.synth ((P.frame.correction^n).mulVec P.vector))) = 0
  rw [Band.Frame.synth_apply,map_smul,map_sum]
  simp only [map_smul,(V.dual e).distinct P.frame h,smul_zero,sum_const_zero,map_zero]

/-- Expand a label over the layer of the same energy at another cutoff. -/
theorem label_expand (h : Available s) (V : Spectrum s T) (P : Label s) (hP : P.energy ≤ T) (n : ℕ) :
    Product.Agrees a M (P.input n) (∑ i : Band.EnergyIndex v T P.energy,
      (Product.exists_section a M).choose (V.entry a M i (P.input 0)) •
        (columnLabel V P.energy i).input n) := by
  let σ := (Product.exists_section a M).choose
  let c (i : Band.EnergyIndex v T P.energy) := σ (V.entry a M i (P.input 0))
  let y (n : ℕ) := ∑ i, c i • (columnLabel V P.energy i).input n
  let x (n : ℕ) := P.input n-y n
  have hx (n : ℕ) : posterior s (x (n+1)) = x n := by
    have h₁ (P : Label s) : posterior s (P.input (n+1)) = P.input n := P.frame.normalized_step n _
    simp only [x,y,map_sub,map_sum,map_smul,h₁]
  have hg (k p : ℕ) (hp : 2 ≤ p) : ∃ C ≥ (0:ℝ), ∀ n, amount v M k p (x n) ≤ C*(b^P.growth)^n := by
    obtain ⟨C₁,hC₁,h₁⟩ := input_growth M P k hp
    choose C₂ hC₂ h₂ using fun i => input_growth M (columnLabel V P.energy i) k hp
    let D (i : Band.EnergyIndex v T P.energy) :=
      (Jet.box (Fin r) M).card * ∑ e ∈ Jet.box (Fin r) M, |coeff e (c i)|
    have hD (i) : 0 ≤ D i := by dsimp only [D]; positivity
    refine ⟨C₁+∑ i, D i*C₂ i,add_nonneg hC₁ (sum_nonneg fun i _ => mul_nonneg (hD i) (hC₂ i)),
      fun n => ?_⟩
    refine (Product.amount_sub v M k hp _ _).trans ?_
    rw [add_mul,sum_mul]
    refine add_le_add (h₁ n) ((amount_total M hp _ _).trans (sum_le_sum fun i _ =>
      (amount_scalar M hp _ _).trans ?_))
    exact (mul_le_mul_of_nonneg_left (h₂ i n) (hD i)).trans_eq (mul_assoc ..).symm
  have hy (e : ℝ) {T' : ℝ} (W : Spectrum s T') (i : Band.EnergyIndex v T' e) (n : ℕ) :
      W.entry a M i (y n) = ∑ j, a.eval M (c j) * W.entry a M i ((columnLabel V P.energy j).input n) := by
    simp only [y,Band.Spectrum.entry,map_sum,map_smul,smul_eq_mul,map_mul]
  have hz {T' : ℝ} (W : Spectrum s T') (e : ℝ) (i : Band.EnergyIndex v T' e) (n : ℕ) :
      W.entry a M i (x n) = 0 := by
    have hs : W.entry a M i (x n) = W.entry a M i (P.input n)-W.entry a M i (y n) := by
      simp only [x,Band.Spectrum.entry,map_sub]
    by_cases hd : e = P.energy
    · subst hd
      refine entry_pull_power a M W n (fun i => ?_) i
      have h₀ : ((posterior s)^n) (x n) = x 0 := by
        have h₁ (l : ℕ) : ((posterior s)^l) (x l) = x 0 := by
          induction l with
          | zero => rfl
          | succ l ih => rw [pow_succ,mul_apply_eq_comp,hx,ih]
        exact h₁ n
      rw [h₀]
      have hv (j : Band.EnergyIndex v T P.energy) : V.entry a M j (x 0) = 0 := by
        have hs : V.entry a M j (x 0) = V.entry a M j (P.input 0)-V.entry a M j (y 0) := by
          simp only [x,Band.Spectrum.entry,map_sub]
        rw [hs,hy,sub_eq_zero]
        have h₁ (q : Band.EnergyIndex v T P.energy) : V.entry a M j ((columnLabel V P.energy q).input 0) = if j = q then 1 else 0 := by
          change a.eval M ((V.dual P.energy).row j ((V.layer P.energy).normalized 0 (Pi.single q 1))) = _
          rw [Band.Frame.normalized_zero,Band.Frame.synth_apply,map_sum,
            sum_eq_single_of_mem q (mem_univ q)]
          · rw [Pi.single_eq_same,one_smul,(V.dual P.energy).exact_column]
            split
            · rw [map_one]
            · rw [map_zero]
          · intro l _ hl
            rw [Pi.single_eq_of_ne hl,map_smul,zero_smul]
        simp only [h₁,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
        exact ((Product.exists_section a M).choose_spec _).symm
      refine ((V.dual P.energy).compatible (a.eval M) (a.eval_tail M) V.cutoff hP V.outside V.inside
        (W.dual P.energy) i (x 0)).trans (sum_eq_zero fun j _ => ?_)
      exact mul_eq_zero_of_right _ (hv j)
    · rw [hs,entry_distinct a M W P hd i n,hy,sum_eq_zero,sub_zero]
      intro j _
      rw [entry_distinct a M W (columnLabel V P.energy j) hd i n,mul_zero]
  intro J
  have hf := pure_zero a M h hx hg hz n J
  rw [map_zero,map_zero] at hf
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
