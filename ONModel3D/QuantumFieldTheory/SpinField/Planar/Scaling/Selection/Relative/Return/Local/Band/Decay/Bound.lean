module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size

/-! Corrected spatial pieces give a uniform bound in a stronger
weighted moment. Applying it at an energy within the spectral gap
preserves an exponential factor when returning to the desired energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Reference Critical MeasureTheory Meet.Reading Meet.Reading.Orbit
open Orbit.Moment (size price size_nonneg price_nonneg)
open Letter.Packet Letter.Packet.Field
open Letter.Period.Local.Control (size_smul)
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : regular hk →ₗ[ℝ] V} {P : Module.End ℝ (regular hk)}

private theorem moment_le {u r : ℕ} (hur : u ≤ r) (x : regular hk) :
    lpNorm x.val u q.toMeasure ≤ lpNorm x.val r q.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (regular_moment x r).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hur))

private theorem costs_global (h : Costs P (LinearMap.ker J)) (hP : Extends P)
    (hJ : Controlled J) (k p : ℕ) (hp : 2 ≤ p) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ≥ (0:ℝ), ∃ c : ℕ → ℝ,
      Summable c ∧ (∀ t, 0 ≤ c t) ∧ ∀ (t : ℕ) (x : regular hk), J x = 0 →
        size hk k p ((P^t) x).val ≤ c t * (C * size hk l r x.val) := by
  obtain ⟨a,c,hc,hc₀,ha⟩ := h k p hp
  obtain ⟨R,F,hR,hF⟩ := frame J
  obtain ⟨L,hL,hFbound⟩ := testLp_bound F (2*p) (by omega)
  obtain ⟨j,p₀,hp₀,M,hM,hJbound⟩ := hJ
  let r := max (2*p) p₀
  let l := a+(j+1)
  let C := Orbit.weight a R * (1+2*L*M)
  have hur : 2*p ≤ r := le_max_left _ _
  have hpr : p ≤ r := by omega
  have hpr₀ : p₀ ≤ r := le_max_right _ _
  have hr : 2 ≤ r := hp.trans hpr
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (weight_one ..)) (by positivity)
  refine ⟨l,r,hpr,C,hC,c,hc,hc₀,fun t x hx => ?_⟩
  let y (n : ℕ) := piece x n - F (J (piece x n))
  have hy (n : ℕ) : Localized (R+n) (y n) :=
    ((piece_local x n).mono (Nat.le_add_left n R)).sub ((hR _).mono (Nat.le_add_right R n))
  have hzero (n : ℕ) : y n ∈ LinearMap.ker J := by
    apply LinearMap.mem_ker.mpr
    dsimp only [y]
    rw [map_sub,hF n _ (piece_local x n),sub_self]
  have hsum : HasSum (fun n => (y n).val) x.val := by
    let G := ((regular hk).subtype.comp F).toContinuousLinearMap
    have hm := G.hasSum ((show Controlled J from ⟨j,p₀,hp₀,M,hM,hJbound⟩).read_sum x)
    rw [hx,map_zero] at hm
    have hh := (piece_absolute x).sum
    rw [piece_sum] at hh
    have hs' := hh.sub hm
    rw [sub_zero] at hs'
    refine hs'.congr_fun fun n => ?_
    change (piece x n).val - G (J (piece x n)) = (y n).val
    rfl
  let w (n : ℕ) := Orbit.weight a (R+n) * lpNorm (y n).val (↑(2*p:ℕ)) q.toMeasure
  have hw₀ (n : ℕ) : 0 ≤ w n := mul_nonneg (zero_le_one.trans (weight_one ..)) lpNorm_nonneg
  have hw (n : ℕ) : w n ≤ C * price hk l r x.val n := by
    let U := lpNorm (piece x n).val r q.toMeasure
    let u := Orbit.weight (j+1) n
    have hU : 0 ≤ U := lpNorm_nonneg
    have hu : 1 ≤ u := weight_one ..
    have hread : ‖J (piece x n)‖ ≤ (2*M)*(u*U) := by
      refine (hJbound _).trans ?_
      have ht := (piece_local x n).size_le j hp₀
      refine (mul_le_mul_of_nonneg_left ht hM).trans ?_
      change M * (2*(u * lpNorm (piece x n).val p₀ q.toMeasure)) ≤ _
      rw [mul_left_comm M 2,← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (moment_le hpr₀ (piece x n)) (zero_le_one.trans hu))
        (mul_nonneg zero_le_two hM)
    have hlocal : lpNorm (y n).val (↑(2*p:ℕ)) q.toMeasure ≤ (1+2*L*M)*(u*U) := by
      have : Fact (1 ≤ ((2*p:ℕ):ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ 2*p by omega)⟩
      change lpNorm (piece x n - F (J (piece x n))).val (↑(2*p:ℕ)) q.toMeasure ≤ _
      rw [← testLp_norm,map_sub]
      refine (norm_sub_le ..).trans ?_
      rw [testLp_norm,testLp_norm]
      have hu₀ := (moment_le hur (piece x n)).trans (le_mul_of_one_le_left hU hu)
      have hF₀ := (hFbound (J (piece x n))).trans (mul_le_mul_of_nonneg_left hread hL)
      exact (add_le_add hu₀ hF₀).trans_eq (by ring)
    change Orbit.weight a (R+n) * lpNorm (y n).val (↑(2*p:ℕ)) q.toMeasure ≤ _
    refine (mul_le_mul (weight_add a R n) hlocal lpNorm_nonneg
      (mul_nonneg (zero_le_one.trans (weight_one ..)) (zero_le_one.trans (weight_one ..)))).trans_eq ?_
    change Orbit.weight a R * Orbit.weight a n * ((1+2*L*M)*(u*U)) =
      C * (Orbit.weight l n * U)
    dsimp only [C,l,u,Orbit.weight]
    rw [pow_add]
    ring
  have hs := (Orbit.Moment.total hk l r hr x).summable.mul_left C
  have hws := Summable.of_nonneg_of_le hw₀ hw hs
  have ht (n : ℕ) : size hk k p ((P^t) (y n)).val ≤ c t * w n :=
    ha t (R+n) (y n) (hzero n) (hy n)
  have hts := Summable.of_nonneg_of_le (fun n => size_nonneg ..) ht (hws.mul_left (c t))
  have hps := hP.power_sum hsum t
  rw [← hps.tsum_eq]
  calc
    _ ≤ ∑' n, size hk k p ((P^t) (y n)).val := Letter.Center.Test.sum_le hp hps.summable hts
    _ ≤ ∑' n, c t * w n := hts.tsum_le_tsum ht (hws.mul_left _)
    _ = c t * ∑' n, w n := tsum_mul_left
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hws.tsum_le_tsum hw hs |>.trans_eq ?_) (hc₀ t)
      rw [tsum_mul_left]
      rfl

variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)

theorem size_decay {T : ℝ} (hT : 3 ≤ T) (k p : ℕ) (hp : 2 ≤ p) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (t : ℕ) (x : regular v.fixed), readings v T x = 0 →
        size v.fixed k p (((atEnergy T v)^t) x).val ≤
          C * ρ^t * size v.fixed l r x.val := by
  obtain ⟨α,hα,hcut⟩ := Digit.Hole.cutoff_gap v.system T
  let d := (T+α)/2
  have hd : T < d := by dsimp [d]; linarith only [hα.1]
  have hd' : d < α := by dsimp [d]; linarith only [hα.1]
  have hα' : 0 ≤ α := (by norm_num : (0:ℝ) ≤ 3).trans (hT.trans hα.1.le)
  have h := (decays_at v hd' hα' hcut).costs (atEnergy_spatialTail v d)
  obtain ⟨l,r,hr,C,hC,c,hc,hc₀,h⟩ := costs_global h (atEnergy_extends v d)
    (readings_controlled v T) k p hp
  let ρ := (width m:ℝ)^(T-d)
  have hb : (1:ℝ) < width m := one_lt_two.trans v.wide
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (sub_neg.mpr hd)
  have hs : 0 ≤ ∑' t, c t := tsum_nonneg hc₀
  refine ⟨l,r,hr,(∑' t,c t)*C,ρ,mul_nonneg hs hC,hρ,hρ',fun t x hx => ?_⟩
  have he : atEnergy T v = ρ • atEnergy d v := atEnergy_scale v T d
  rw [he,smul_pow,LinearMap.smul_apply,size_smul,Real.norm_of_nonneg (pow_nonneg hρ.le _)]
  refine (mul_le_mul_of_nonneg_left (h t x hx) (pow_nonneg hρ.le _)).trans ?_
  have hct : c t ≤ ∑' t, c t := by simpa using hc.sum_le_tsum {t} (fun u _ => hc₀ u)
  calc
    _ ≤ ρ^t * ((∑' t,c t)*(C*size v.fixed l r x.val)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hct (mul_nonneg hC (size_nonneg ..)))
        (pow_nonneg hρ.le _)
    _ = _ := by ring

theorem reverse_size_decay {T : ℝ} (hT : 3 ≤ T) (k p : ℕ) (hp : 2 ≤ p) :
    ∃ l r : ℕ, p ≤ r ∧ ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (t : ℕ) (x : regular v.fixed), readings v T x = 0 →
        size v.fixed k p (((LocalTest.reverse v.estimates)^t) x).val ≤
          C * (((width m:ℝ)^(-T))*ρ)^t * size v.fixed l r x.val := by
  obtain ⟨l,r,hr,C,ρ,hC,hρ,hρ',h⟩ := size_decay v hT k p hp
  refine ⟨l,r,hr,C,ρ,hC,hρ,hρ',fun t x hx => ?_⟩
  have hzero : atEnergy 0 v = LocalTest.reverse v.estimates := by simp [atEnergy]
  have he := atEnergy_scale v 0 T
  rw [hzero,zero_sub] at he
  have hw : (0:ℝ) ≤ width m := Nat.cast_nonneg _
  have hmul : 0 ≤ ((width m:ℝ)^(-T))^t := pow_nonneg (Real.rpow_nonneg hw _) _
  rw [he,smul_pow,LinearMap.smul_apply,size_smul,Real.norm_of_nonneg hmul,mul_pow]
  exact (mul_le_mul_of_nonneg_left (h t x hx) hmul).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
