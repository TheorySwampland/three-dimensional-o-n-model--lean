module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import Mathlib.Tactic.Ring

/-! A mixed raw moment is bounded by the sum of absolute moments of the
same degree after normalizing each insertion separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Real

private theorem abs_product_le_power_sum {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    |∏ i, v i| ≤ ∑ i, |v i|^m := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) Finset.univ_nonempty
  calc
    _ = ∏ j, |v j| := Finset.abs_prod _ _
    _ ≤ ∏ _ : Fin m, |v i| := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax
    _ = |v i|^m := Fin.prod_const m _
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin m => |v j|^m)
      (fun _ _ => pow_nonneg (abs_nonneg _) _) hi

private theorem continuous_reading_product (l : List RealTest) :
    Continuous (fun ω : Field 2 => (l.map (fun f => field f ω)).prod) := by
  induction l with
  | nil => exact continuous_const
  | cons f l ih => exact (continuous_field f).mul ih

private theorem rawMoment_unit_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : FieldLaw 2} {q : RealTest} {R : ℝ},
      FirstZero.RegularLaw Q → Collision.Window q → (Collision.moment Q [q] [q]).re ≤ R^2 →
      1 ≤ R → 1 ≤ partition Q q → ∀ l : List RealTest, l.length = n →
      (∀ f ∈ l, Collision.Window f) → (∀ f ∈ l, (Collision.moment Q [f] [f]).re ≤ 1) →
      |rawMoment Q q l| ≤ C*R^n := by
  obtain ⟨C,hC,h⟩ := tilted_moment n
  refine ⟨n*C,by positivity,fun {Q q R} hr hq hq₂ hR hZ l hl hwin hunit => ?_⟩
  let v (i : Fin l.length) (ω : Field 2) := field (l.get i) ω
  have hi (i : Fin l.length) := h hr hq (hwin _ (List.get_mem l i)) hq₂
    (hunit _ (List.get_mem l i)) hR hZ
  have hsum : Integrable (fun ω => ∑ i : Fin l.length, |v i ω|^n * exp (field q ω)) Q.toMeasure :=
    integrable_finsetSum _ (fun i _ => (hi i).1)
  have he (ω : Field 2) : (l.map (fun f => field f ω)).prod = ∏ i : Fin l.length, v i ω := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  have hb (ω : Field 2) :
      |(l.map (fun f => field f ω)).prod * exp (field q ω)| ≤
        ∑ i : Fin l.length, |v i ω|^n * exp (field q ω) := by
    rw [he,abs_mul,abs_exp,← Finset.sum_mul]
    have hp : |∏ i, v i ω| ≤ ∑ i : Fin l.length, |v i ω|^n := by
      simpa only [← hl] using abs_product_le_power_sum (show 0 < l.length by rwa [hl])
        (fun i => v i ω)
    exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
  have ht := ((continuous_reading_product l).mul (continuous_field q).rexp).abs
  have hI := hsum.mono_nonneg ht.aestronglyMeasurable (.of_forall fun _ => abs_nonneg _) (.of_forall hb)
  have hZ0 : 0 < partition Q q := zero_lt_one.trans_le hZ
  rw [rawMoment,abs_div,abs_of_pos hZ0]
  apply (div_le_iff₀ hZ0).mpr
  calc
    _ ≤ ∫ ω, |(l.map (fun f => field f ω)).prod * exp (field q ω)| ∂Q.toMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, ∑ i : Fin l.length, |v i ω|^n * exp (field q ω) ∂Q.toMeasure :=
      integral_mono hI hsum hb
    _ = ∑ i : Fin l.length, ∫ ω, |v i ω|^n * exp (field q ω) ∂Q.toMeasure :=
      integral_finsetSum _ (fun i _ => (hi i).1)
    _ ≤ ∑ _i : Fin l.length, C*R^n*partition Q q :=
      Finset.sum_le_sum fun i _ => (hi i).2
    _ = _ := by
      simp only [Fin.sum_const, nsmul_eq_mul, hl]
      ring

private theorem normalized_product (l : List (RealTest × ℝ)) (hpos : ∀ u ∈ l, 0 < u.2)
    (ω : Field 2) :
    ((l.map Prod.fst).map (fun f => field f ω)).prod =
      (l.map Prod.snd).prod * ((l.map (fun u => u.2⁻¹ • u.1)).map (fun f => field f ω)).prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu : u.2 ≠ 0 := (hpos u (List.mem_cons_self ..)).ne'
    have hl := ih (fun v hv => hpos v (List.mem_cons_of_mem _ hv))
    have he : field u.1 ω = u.2*field (u.2⁻¹ • u.1) ω := by
      rw [field_smul,← mul_assoc,mul_inv_cancel₀ hu,one_mul]
    simp only [List.map_cons,List.prod_cons]
    rw [hl,he]
    ring

theorem rawMoment_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : FieldLaw 2} {q : RealTest} {R : ℝ},
      FirstZero.RegularLaw Q → Collision.Window q → (Collision.moment Q [q] [q]).re ≤ R^2 →
      1 ≤ R → 1 ≤ partition Q q → ∀ l : List (RealTest × ℝ), l.length = n →
      (∀ u ∈ l, Collision.Window u.1) → (∀ u ∈ l, 0 < u.2) →
      (∀ u ∈ l, (Collision.moment Q [u.1] [u.1]).re ≤ u.2^2) →
      |rawMoment Q q (l.map Prod.fst)| ≤ C*R^n*(l.map Prod.snd).prod := by
  obtain ⟨C,hC,h⟩ := rawMoment_unit_bound n hn
  refine ⟨C,hC,fun {Q q R} hr hq hq₂ hR hZ l hl hwin hpos hnorm => ?_⟩
  let m := l.map (fun u => u.2⁻¹ • u.1)
  have hm : m.length = n := by simpa only [m,List.length_map] using hl
  have hmwin (f : RealTest) (hf : f ∈ m) : Collision.Window f := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    refine ⟨(hwin u hu).1.smul_left,fun x => ?_⟩
    rw [smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hpos u hu).le) ((hwin u hu).2 x)
  have hmunit (f : RealTest) (hf : f ∈ m) : (Collision.moment Q [f] [f]).re ≤ 1 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    calc
      _ = (u.2⁻¹)^2 * (Collision.moment Q [u.1] [u.1]).re := by
        rw [Collision.moment_smul_left,Collision.moment_smul_right,
          Complex.re_ofReal_mul,Complex.re_ofReal_mul]
        ring
      _ ≤ (u.2⁻¹)^2 * u.2^2 := mul_le_mul_of_nonneg_left (hnorm _ hu) (sq_nonneg _)
      _ = 1 := by rw [← mul_pow,inv_mul_cancel₀ (hpos u hu).ne',one_pow]
  have hprod : 0 ≤ (l.map Prod.snd).prod :=
    List.prod_nonneg fun x hx => by
      obtain ⟨u,hu,he⟩ := List.mem_map.mp hx
      exact he ▸ (hpos _ hu).le
  have hmom : rawMoment Q q (l.map Prod.fst) =
      (l.map Prod.snd).prod * rawMoment Q q m := by
    unfold rawMoment
    simp_rw [normalized_product l hpos,mul_assoc]
    rw [integral_const_mul,mul_div_assoc]
  rw [hmom,abs_mul,abs_of_nonneg hprod,mul_comm (C*R^n)]
  exact mul_le_mul_of_nonneg_left (h hr hq hq₂ hR hZ m hm hmwin hmunit) hprod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
