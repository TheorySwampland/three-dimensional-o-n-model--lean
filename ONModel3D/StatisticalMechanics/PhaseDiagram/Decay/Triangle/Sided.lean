module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Plateau
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Face
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Action

/-! The defect of a source near the origin in a Laplace window beyond a coordinate plane,
non-gaussianity/arrival/side.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window two windowed)
open Infrared (scalarLaplace)
open Radial (rad excess)
open Fourth (green form cube cube_apply reflect reflect_apply laplace_reflect)
open Ratio (IsSource defect)
open Ratio.Trace (leg reflected side height)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l s : ℕ} {K : ℝ}

/-- The mirror of the half-integer plane next to the source. -/
abbrev turn (m : ℤ) (f : Window) : Window := reflect (.axis 0) m f

theorem mirror_coord (m : ℤ) (x : Site) :
    (Normal.axis 0).mirror m x 0 = m - x 0 ∧ ∀ k, k ≠ 0 → (Normal.axis 0).mirror m x k = x k := by
  rw [Normal.axis_mirror]
  refine ⟨by simp [QFTInfra.LatticeMaximalCorrelation.axisReflection], fun k hk => by
    simp [QFTInfra.LatticeMaximalCorrelation.axisReflection, hk]⟩

theorem rad_mirror (m : ℤ) (x : Site) :
    rad ((Normal.axis 0).mirror m x) ≤ rad x + m.natAbs := by
  obtain ⟨h0, h1⟩ := mirror_coord m x
  refine Radial.rad_le_iff.mpr fun k => ?_
  have hk := Radial.natAbs_le_rad x k
  by_cases h : k = 0
  · subst h
    rw [h0]
    omega
  · rw [h1 k h]
    omega

theorem turn_turn (m : ℤ) (f : Window) : turn m (turn m f) = f := by
  ext x
  rw [turn, turn, reflect_apply, reflect_apply, Normal.mirror_involutive]

theorem mem_turn {m : ℤ} {f : Window} {x : Site} (hx : x ∈ (turn m f).support) :
    (Normal.axis 0).mirror m x ∈ f.support := by
  rw [Finsupp.mem_support_iff] at hx ⊢
  rwa [turn, reflect_apply] at hx

theorem two_turn (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hij : i ≠ j) (m : ℤ) (f g : Window) : two i j ν (turn m f) (turn m g) = two i j ν f g := by
  rw [two_green hs hij, two_green hs hij, green, green]
  simp only [turn, ← Fourth.field_reflect]
  have hc : Continuous fun σ : SpinConfiguration N => Fourth.field i f σ * Fourth.field i g σ :=
    (Fourth.continuous_field i f).mul (Fourth.continuous_field i g)
  exact congrArg _ (Ratio.Trace.Shift.integral_preserving ((Normal.axis 0).mirror_preserving hr m) hc)

theorem two_exchange (hs : IsSpinSymmetric ν) (hij : i ≠ j) (f g : Window) :
    two i j ν f g = two i j ν g f := by
  rw [two_green hs hij, two_green hs hij, Fourth.green_comm]

/-- The two volume pairings of the comparison: the products of two-point functions between
the plateau and the Laplace window cancel. -/
theorem volume_pair (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hij : i ≠ j) (m : ℤ) (q D : Window) :
    2 * reflected i j ν 0 m (leg q * leg (turn m D)) (leg q * leg (turn m D)) -
        reflected i j ν 0 m (leg q * leg q) (leg (turn m D) * leg (turn m D)) =
      2 * two i j ν q (turn m q) * two i j ν (turn m D) D -
        16 * form i j ν q (turn m D) (turn m q) D + 8 * form i j ν q q D D := by
  have h1 : two i j ν (turn m D) (turn m q) = two i j ν q D := by
    rw [two_turn hr hs hij, two_exchange hs hij]
  rw [reflected_two, reflected_two]
  change 2 * windowed i j ν {q, turn m D} {turn m q, turn m (turn m D)} -
    windowed i j ν {q, q} {turn m (turn m D), turn m (turn m D)} = _
  rw [turn_turn, quad hs hij, quad hs hij, h1]
  ring

theorem sided (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hp : PairSeam i j ν)
    (hm : Mixed i j ν) : Sided i j ν := by
  intro K₀
  obtain ⟨hr, hs, _⟩ := Current.signed h
  obtain ⟨C, s₁, l₁, hC, hm⟩ := hm
  obtain ⟨G, hG, hg⟩ := Fourth.exists_green_bound h hs i
  set s := s₁ + 10 with hsd
  set K := |K₀| + 1 with hKd
  have hK : 0 < K := by positivity
  have hK₀ : K₀ ≤ K := (le_abs_self _).trans (by linarith)
  let T := 4 * G * 32 ^ 5 * (K ^ 2 * 2 ^ 31 * 32 ^ s) + 24 * K ^ 2 * 1024 ^ s
  refine ⟨K ^ 2 * 2 ^ 37 * 64 ^ s + C ^ 2 * T + K ^ 2 * C * 1024 ^ s, s, l₁ + s + 20,
    by positivity, fun l p φ hl hp0 hφ hφK hDK => ?_⟩
  replace hφK (x) := (hφK x).trans hK₀
  replace hDK (x) := (hDK x).trans (div_le_div_of_nonneg_right hK₀ (by positivity : (0:ℝ) ≤ 4 ^ l))
  -- the scales
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 2 ^ (l - 8) := ⟨_, rfl⟩
  have hpow (a b : ℕ) (hb : l + a = l - 8 + b) : 2 ^ (l + a) = 2 ^ b * e := by
    rw [hb, pow_add, he, mul_comm]
  have e0 : 2 ^ l = 256 * e := by simpa using hpow 0 8 (by omega)
  have e3 : 2 ^ (l + 3) = 2048 * e := by simpa using hpow 3 11 (by omega)
  have e5 : 2 ^ (l + 5) = 8192 * e := by simpa using hpow 5 13 (by omega)
  have e2 : 2 ^ (l + 2) = 1024 * e := by simpa using hpow 2 10 (by omega)
  have em3 : 2 ^ (l - 3) = 32 * e := by
    rw [he, show l - 3 = (l - 8) + 5 by omega, pow_add]; ring
  have em6 : 2 ^ (l - 6) = 4 * e := by
    rw [he, show l - 6 = (l - 8) + 2 by omega, pow_add]; ring
  have em7 : 2 ^ (l - 7) = 2 * e := by
    rw [he, show l - 7 = (l - 8) + 1 by omega, pow_add]; ring
  have e16 : 16 ≤ e := by
    rw [he]
    calc 16 = 2 ^ 4 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hgap : 2 ^ (l - s - 3) ≤ e := by
    rw [he]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hbig : 2 ^ (l + 5) ≤ 2 ^ (l + s) := Nat.pow_le_pow_right two_pos (by omega)
  set m : ℤ := 2 ^ (l - 3) + 1 with hmd
  have hm' : m = 32 * e + 1 := by
    rw [hmd]
    have : ((2 ^ (l - 3) : ℕ) : ℤ) = 32 * e := by rw [em3]; push_cast; ring
    push_cast at this
    rw [this]
  set D := scalarLaplace φ with hD
  set q := plateau l with hq
  obtain ⟨U, hU, hUb, hmix⟩ := hm l p (by omega) hp0
  obtain ⟨ω, hω⟩ := hp m (by rw [hm']; exact ⟨16 * e, by ring⟩)
  -- the supports
  have sφ {x : Site} (hx : x ∈ φ.support) : 64 * (e:ℤ) ≤ x 0 ∧ rad x ≤ 1024 * e := by
    obtain ⟨h1, h2⟩ := hφ x hx
    have h3 : ((2 ^ l : ℕ) : ℤ) = 256 * e := by rw [e0]; push_cast; ring
    push_cast at h3
    rw [h3] at h1
    exact ⟨by omega, by rw [e0] at h2; omega⟩
  have sD {x : Site} (hx : x ∈ D.support) : 64 * (e:ℤ) - 1 ≤ x 0 ∧ rad x ≤ 1024 * e + 1 := by
    refine Fourth.laplace_support (A := fun x => 64 * (e:ℤ) - 1 ≤ x 0 ∧ rad x ≤ 1024 * e + 1)
      (fun y hy k => ?_) x hx
    obtain ⟨h1, h2⟩ := sφ hy
    have h3 := Radial.natAbs_le_rad (Infrared.step k) 0
    rw [Radial.rad_step] at h3
    have h4 := rad_sub_le y (Infrared.step k)
    have h5 := rad_sub_le y (-Infrared.step k)
    rw [Radial.rad_step] at h4
    rw [Radial.rad_neg, Radial.rad_step, sub_neg_eq_add] at h5
    rw [← sub_eq_add_neg]
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have sφ' {x : Site} (hx : x ∈ (turn m φ).support) :
      x 0 ≤ -(32 * (e:ℤ)) + 1 ∧ rad x ≤ 1056 * e + 1 := by
    obtain ⟨h1, h2⟩ := sφ (mem_turn hx)
    have h3 := rad_mirror m ((Normal.axis 0).mirror m x)
    rw [Normal.mirror_involutive] at h3
    rw [(mirror_coord m x).1] at h1
    omega
  have sD' {x : Site} (hx : x ∈ (turn m D).support) :
      x 0 ≤ -(32 * (e:ℤ)) + 2 ∧ rad x ≤ 1056 * e + 2 := by
    obtain ⟨h1, h2⟩ := sD (mem_turn hx)
    have h3 := rad_mirror m ((Normal.axis 0).mirror m x)
    rw [Normal.mirror_involutive] at h3
    rw [(mirror_coord m x).1] at h1
    omega
  have sq {x : Site} (hx : x ∈ q.support) : x 0 ≤ 5 * (e:ℤ) ∧ rad x ≤ 2049 * e := by
    obtain ⟨h1, h2⟩ := plateau_support hx
    have h3 : ((2 ^ (l - 6) : ℕ) : ℤ) + ((2 ^ (l - 8) : ℕ) : ℤ) = 5 * e := by
      rw [em6, ← he]; push_cast; ring
    push_cast at h3
    rw [e3, ← he] at h2
    exact ⟨h1.trans_eq h3, by omega⟩
  have sq' {x : Site} (hx : x ∈ (turn m q).support) : rad x ≤ 2081 * e + 1 := by
    obtain ⟨h1, h2⟩ := sq (mem_turn hx)
    have h3 := rad_mirror m ((Normal.axis 0).mirror m x)
    rw [Normal.mirror_involutive] at h3
    omega
  have sp {x : Site} (hx : x ∈ p.support) : rad x ≤ e := by
    have h1 := Radial.mem_box_iff.mp (hp0.support hx)
    rw [e0] at h1
    omega
  have sU {x : Site} (hx : x ∈ U.support) : rad x ≤ 2 * e := by
    have h1 := Radial.mem_box_iff.mp (hU hx)
    rwa [em7] at h1
  have one {x : Site} (h0 : x 0 ≤ 3 * (e:ℤ)) (h1 : rad x ≤ 2047 * e) : q x = 1 := by
    refine plateau_eq_one ?_ (by rw [e3, ← he]; omega)
    have h3 : ((2 ^ (l - 6) : ℕ) : ℤ) = 4 * e := by rw [em6]; push_cast; ring
    have h4 : ((2 ^ (l - 8) : ℕ) : ℤ) = e := by rw [← he]
    push_cast at h3 h4
    rw [h3, h4]
    omega
  have co (x : Site) : x 0 ≤ (rad x : ℤ) := by
    have := Radial.natAbs_le_rad x 0
    omega
  -- the comparison on the seam
  have hside {f : Window} (hf : ∀ x ∈ f.support, 2 * x 0 ≤ m) : ↑f.support ⊆ side 0 false m :=
    fun x hx => by simpa [side] using hf x (Finset.mem_coe.mp hx)
  have hdom {f : Window} {a : ℝ} (ha : ∀ x, |f x| ≤ a)
      (hf : ∀ x ∈ f.support, x 0 ≤ 3 * (e:ℤ) ∧ rad x ≤ 2047 * e) (x : Site) :
      |f x| ≤ a * q x := by
    by_cases hx : x ∈ f.support
    · rw [one (hf x hx).1 (hf x hx).2, mul_one]
      exact ha x
    · rw [Finsupp.notMem_support_iff.mp hx, abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (ha x)) (plateau_nonneg l x)
  have bD' (x) : |turn m D x| ≤ K / 4 ^ l := by
    rw [turn, reflect_apply]
    exact hDK _
  have key := seam_square hω hp0.nonneg (plateau_nonneg l) (u := U) (d := turn m D)
    (hdom hUb fun x hx => ⟨(co x).trans (by have := sU hx; omega), (sU hx).trans (by omega)⟩)
    (hdom bD' fun x hx => ⟨(sD' hx).1.trans (by omega), (sD' hx).2.trans (by omega)⟩)
    (hside fun x hx => by have := co x; have := sp hx; omega)
    (hside fun x hx => by have := (sq hx).1; omega)
    (hside fun x hx => by have := co x; have := sU hx; omega)
    (hside fun x hx => by have := (sD' hx).1; omega)
  have hh : height false m = m := rfl
  rw [hh, ← hq, volume_pair hr hs hij, reflected_two] at key
  change 0 ≤ windowed i j ν {p, p} {turn m (turn m D), turn m (turn m D)} + _ + _ at key
  rw [turn_turn] at key
  -- the volume terms
  have hcube {f : Window} {a : ℝ} {n : ℕ} (ha : ∀ x, |f x| ≤ a)
      (hf : ∀ x ∈ f.support, rad x ≤ 2 ^ n) (x : Site) : |f x| ≤ a * cube (2 ^ n) x := by
    by_cases hx : x ∈ f.support
    · rw [cube_apply, ite_eq_left (Radial.mem_box_iff.mpr (hf x hx)), mul_one]
      exact ha x
    · rw [Finsupp.notMem_support_iff.mp hx, abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (ha x)) (Fourth.cube_nonneg _ x)
  have bq (x) : |q x| ≤ 1 := by
    rw [abs_of_nonneg (plateau_nonneg l x)]
    exact plateau_le_one l x
  have bq' (x) : |turn m q x| ≤ 1 := by
    rw [turn, reflect_apply]
    exact bq _
  have hE := excess_nonneg h i j (l - s)
  have hF := deficit_nonneg (ν := ν) h hij (l + s)
  have t1 : |two i j ν q (turn m q)| ≤ 2 * (G * 32 ^ (l + 5)) := by
    rw [two_green hs hij, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left (hg (l + 5) _ _ ?_ ?_) zero_le_two
    · simpa only [one_mul] using hcube bq fun x hx => (sq hx).2.trans (by rw [e5]; omega)
    · simpa only [one_mul] using hcube bq' fun x hx => (sq' hx).trans (by rw [e5]; omega)
  have t2 : |two i j ν (turn m D) D| ≤
      K ^ 2 * 2 ^ 31 * 32 ^ s * 2 ^ l * excess (charge i j 1 ν) (l - s) := by
    rw [turn, hD, laplace_reflect (.axis 0)]
    refine two_laplace h hij (by omega) hK (hcube (fun x => ?_) fun x hx => (sφ' hx).2.trans
      (by rw [e3]; omega)) (hcube hφK fun x hx => (sφ hx).2.trans (by rw [e3]; omega))
      fun x hx y hy => hgap.trans ?_
    · rw [reflect_apply]
      exact hφK _
    · have h1 := (sφ' hx).1
      have h2 := (sφ hy).1
      have h3 := co (y - x)
      rw [Pi.sub_apply] at h3
      omega
  have hKl : 0 ≤ K / 4 ^ l := by positivity
  have big {n : ℕ} (hn : n ≤ 8192 * e) : n ≤ 2 ^ (l + s) := by
    rw [← e5] at hn
    exact hn.trans hbig
  have f1 := form_cost (s := s) h hij zero_le_one hKl zero_le_one hKl
    (hcube bq fun x hx => big ((sq hx).2.trans (by omega)))
    (hcube bD' fun x hx => big ((sD' hx).2.trans (by omega)))
    (hcube bq' fun x hx => big ((sq' hx).trans (by omega)))
    (hcube hDK fun x hx => big ((sD hx).2.trans (by omega)))
  have f2 := form_cost (s := s) h hij zero_le_one zero_le_one hKl hKl
    (hcube bq fun x hx => big ((sq hx).2.trans (by omega)))
    (hcube bq fun x hx => big ((sq hx).2.trans (by omega)))
    (hcube hDK fun x hx => big ((sD hx).2.trans (by omega)))
    (hcube hDK fun x hx => big ((sD hx).2.trans (by omega)))
  have p1 : two i j ν p D ^ 2 ≤ K ^ 2 * 2 ^ 37 * 64 ^ s * excess (charge i j 1 ν) (l - s) := by
    refine two_source h hij (by omega) hp0 hK.le hφK (fun x hx => Radial.mem_box_iff.mpr
      ((sφ hx).2.trans (by rw [e2]))) fun x hx y hy => hgap.trans ?_
    have h1 := co x
    have h2 := sp hx
    have h3 := (sφ hy).1
    have h4 := co (y - x)
    rw [Pi.sub_apply] at h4
    omega
  have c1 := excess_le_cost (ν := ν) h hij s l
  have c2 := deficit_le_cost h i j s l
  have c3 := cost_mono (s := s₁) (s' := s) (l := l) h hij (by omega) (by omega)
  have c0 := cost_nonneg (ν := ν) h hij s l
  set c := cost i j ν s l
  have t3 : 2 * two i j ν q (turn m q) * two i j ν (turn m D) D ≤
      4 * G * 32 ^ 5 * (K ^ 2 * 2 ^ 31 * 32 ^ s) * 64 ^ l * c := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * (2 * (G * 32 ^ (l + 5))) * (K ^ 2 * 2 ^ 31 * 32 ^ s * 2 ^ l * c) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left t1 zero_le_two)
            (t2.trans (mul_le_mul_of_nonneg_left c1 (by positivity))) (abs_nonneg _)
            (by positivity)
      _ = _ := by
          rw [show (64:ℝ) ^ l = 32 ^ l * 2 ^ l by rw [← mul_pow]; norm_num, pow_add]
          ring
  have hfour : (K / 4 ^ l) * (K / 4 ^ l) * (1024 ^ s * 1024 ^ l) = K ^ 2 * 1024 ^ s * 64 ^ l := by
    rw [show (1024:ℝ) ^ l = 4 ^ l * 4 ^ l * 64 ^ l by rw [← mul_pow, ← mul_pow]; norm_num]
    field_simp
  have f3 {F : ℝ} (hF1 : |F| ≤ K ^ 2 * 1024 ^ s * 64 ^ l * Fourth.deficit i j ν (l + s)) :
      |F| ≤ K ^ 2 * 1024 ^ s * 64 ^ l * c :=
    hF1.trans (mul_le_mul_of_nonneg_left c2 (by positivity))
  have g1 := f3 (f1.trans_eq (by rw [← hfour]; ring))
  have g2 := f3 (f2.trans_eq (by rw [← hfour]; ring))
  have volume : 2 * two i j ν q (turn m q) * two i j ν (turn m D) D -
      16 * form i j ν q (turn m D) (turn m q) D + 8 * form i j ν q q D D ≤ T * 64 ^ l * c := by
    have a1 := (abs_le.mp g1).1
    have a2 := (abs_le.mp g2).2
    change _ ≤ (4 * G * 32 ^ 5 * (K ^ 2 * 2 ^ 31 * 32 ^ s) + 24 * K ^ 2 * 1024 ^ s) * 64 ^ l * c
    linarith
  have v1 := mul_le_mul_of_nonneg_left volume (by positivity : 0 ≤ 2 * (C / 8 ^ l) ^ 2)
  have v2 := mul_le_mul_of_nonneg_left (hmix.trans (mul_le_mul_of_nonneg_left c3 (by positivity)))
    (by positivity : 0 ≤ 2 * (K / 4 ^ l) ^ 2)
  have w1 : 2 * (C / 8 ^ l) ^ 2 * (T * 64 ^ l * c) = 2 * (C ^ 2 * T * c) := by
    rw [show (64:ℝ) ^ l = 8 ^ l * 8 ^ l by rw [← mul_pow]; norm_num]
    field_simp
  have w2 : 2 * (K / 4 ^ l) ^ 2 * (C * 16 ^ l * (1024 ^ s * c)) = 2 * (K ^ 2 * C * 1024 ^ s * c) := by
    rw [show (16:ℝ) ^ l = 4 ^ l * 4 ^ l by rw [← mul_pow]; norm_num]
    field_simp
  rw [w1] at v1
  rw [w2] at v2
  have p2 := p1.trans (mul_le_mul_of_nonneg_left c1 (by positivity))
  rw [defect, ← pow_two]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
