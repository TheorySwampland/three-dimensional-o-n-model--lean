module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Axis

/-! The two-point function of the residues is that of the ordinary labels. The reflected square
of the residue minus the ordinary label vanishes by the bound for axial displacements, and the
Cauchy inequality across one coordinate plane gives all displacements, tensor/close.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_sq_le complex_nonneg)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε r : ℝ} {p q : Space} {L R : ℕ} {a : Fin 3}

theorem combination_conj (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (T : List (ℝ × List Atom)) (σ : SpinConfiguration N) : conj (combination i j ν R T σ) =
      combination i j ν R (T.map fun t => (t.1,mirrored id t.2)) σ := by
  simp only [combination,map_list_sum,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply,map_mul,Complex.conj_ofReal,value_mirrored,Function.comp_id]

/-- The mean of one residue minus the label against another one. -/
theorem gap_pair (L : ℕ) (ε : ℝ) (p q : Space) (R : ℕ) :
    ∫ σ, (combination i j ν R (gapWord i j ν L ε p R) σ *
      conj (combination i j ν R (gapWord i j ν L ε q R) σ)).re ∂ν.toMeasure = gap i j ν L ε p q R := by
  have hc (T : List (ℝ × List Atom)) := continuous_combination i j ν R T
  simp only [combination_conj]
  have h1 (T U : List (ℝ × List Atom)) : ∫ σ, (combination i j ν R T σ * combination i j ν R U σ).re
      ∂ν.toMeasure = (T.map fun t => t.1 * (U.map fun u => u.1 * mean i j ν R (u.2 ++ t.2)).sum).sum := by
    have h2 : ∫ σ, (combination i j ν R T σ * combination i j ν R U σ).re ∂ν.toMeasure =
        (∫ σ, combination i j ν R T σ * combination i j ν R U σ ∂ν.toMeasure).re :=
      integral_re (((hc T).mul (hc U)).integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [h2,combination_mean i j ν R T (hc U)]
    refine congrArg List.sum (List.map_congr_left fun t _ => congrArg _ ?_)
    simp only [mul_comm (value i j ν R t.2 _)]
    rw [combination_mean i j ν R U (continuous_value i j ν R t.2)]
    refine congrArg List.sum (List.map_congr_left fun u _ => congrArg _ ?_)
    simp only [mean,value_append]
  rw [h1]
  have h2 : read i j ν (.spot true p :: taken false L ε q) R =
      mean i j ν R [.wave true (shell L ε q R),.pole false (corner R q),.site true (corner R p)] :=
    read_perm (W := taken false L ε q ++ [.spot true p])
      (List.perm_append_comm (l₁ := [Piece.spot true p]))
  have h3 : read i j ν (taken true L ε p ++ taken false L ε q) R = mean i j ν R
      [.wave true (shell L ε q R),.pole false (corner R q),.wave false (shell L ε p R),
        .pole true (corner R p)] := read_perm (List.perm_append_comm (l₁ := taken true L ε p))
  have h4 : read i j ν [.spot true p,.spot false q] R =
      mean i j ν R [.site false (corner R q),.site true (corner R p)] :=
    read_perm (W := [.spot false q,.spot true p]) (.swap _ _ _)
  have h5 : read i j ν (.spot false q :: taken true L ε p) R = mean i j ν R
      [.site false (corner R q),.wave false (shell L ε p R),.pole true (corner R p)] := rfl
  have hid (w : Site →₀ ℝ) : w.mapDomain (fun x => x) = w := Finsupp.mapDomain_id
  rw [gap,h2,h3,h4,h5]
  simp only [gapWord,residueWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mirrored,
    Atom.push,Atom.flip,Atom.site,id,hid,List.cons_append,List.nil_append,
    Bool.not_true,Bool.not_false]
  ring

theorem gap_local (L : ℕ) (ε : ℝ) (p : Space) (R : ℕ) (σ τ : SpinConfiguration N)
    (h : Set.EqOn σ τ (sites (residueWord L ε p R))) :
    combination i j ν R (gapWord i j ν L ε p R) σ = combination i j ν R (gapWord i j ν L ε p R) τ := by
  have h1 := value_local (i := i) (j := j) (ν := ν) (R := R) (residueWord L ε p R) σ τ h
  have h2 : value i j ν R [.site true (corner R p)] σ = value i j ν R [.site true (corner R p)] τ :=
    value_local _ σ τ fun x hx => by
      obtain ⟨d,hd,hx⟩ := hx
      rw [List.mem_singleton.mp hd] at hx
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
      exact h (show corner R p ∈ sites (residueWord L ε p R) from
        ⟨.pole true (corner R p),by simp [residueWord],Finset.mem_singleton_self _⟩)
  simp only [combination,gapWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h1,h2]

theorem gap_sites (hε : 0 < ε) (hR : 1 ≤ R) (h2 : 2 / (R:ℝ) ≤ ε) {x : Site}
    (hx : x ∈ sites (residueWord L ε p R)) (a : Fin 3) : |(x a : ℝ) - p a * R| ≤ 3 / 2 * ε * R := by
  refine site_coord hR ?_ a
  obtain ⟨d,hd,hx⟩ := hx
  simp only [residueWord,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact (well_region hε p (sample_support hx).2).2
  · rw [Finset.mem_singleton.mp hx]
    exact (Tensor.norm_corner_le hR p).trans (by linarith)

theorem gap_comm (L : ℕ) (ε : ℝ) (p q : Space) (R : ℕ) :
    gap i j ν L ε p q R = gap i j ν L ε q p R := by
  rw [← gap_pair,← gap_pair]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem slide_single (p : Space) (a : Fin 3) (t : ℝ) : slide p a t = p + EuclideanSpace.single a t := by
  ext l
  by_cases hl : l = a
  · subst hl
    simp [slide]
  · simp [slide,hl]

theorem rigid (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) : Rigid i j ν := by
  have hb := hf.bounded h hij
  have he := hf.expansion h hij
  have hc := hf.constant h hij
  have hp' := hf.positive h hij
  have hx := rigid_axis h hij hf
  -- the bound of the reflected square for axial displacements
  have key (p : Space) (a : Fin 3) (t ε : ℝ) (L : ℕ) (hε : 0 < ε) (ht : 32 * ε < t)
      (hL : ‖p‖ + t + 8 * ε < L) : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
        gap i j ν L ε p (slide p a t) R ≤ η := by
    intro η hη
    have ht0 : 0 < t := by linarith
    have hn := slide_norm p a ht0.le
    have hap : Apart (8 * ε) p (slide p a t) := ⟨fun h => by
      rw [← h,sub_self,norm_zero] at hn
      linarith,fun l => by
      by_cases hl : l = a
      · right
        rw [hl,slide_self,sub_add_cancel_left,abs_neg,abs_of_pos ht0]
        linarith
      · exact .inl (slide_image p a t l hl)⟩
    have hq : ‖slide p a t‖ ≤ ‖p‖ + t := by
      have := norm_le_norm_add_norm_sub' (slide p a t) p
      rwa [norm_sub_rev,hn] at this
    have h1 := gap_limit he hc hp' hε le_rfl hap (L := L) (by linarith) (by linarith)
    filter_upwards [h1.eventually_le_const (half_pos hη),hx p a t (8 * ε) ε L hε (by linarith)
      (by linarith) (by linarith) (η / 2) (half_pos hη)] with R h2 h3
    have hn' : ‖p - (p + EuclideanSpace.single a t)‖ = t := by rw [← slide_single]; exact hn
    rw [slide_single,hn'] at h2
    rw [slide_single]
    linarith
  -- the case of two points in the order of the axis
  have claim (p q : Space) (a : Fin 3) (ε : ℝ) (L : ℕ) (hε : 0 < ε) (ht : 32 * ε < q a - p a)
      (hap : Apart (8 * ε) p q) (hL : ‖p‖ + ‖q‖ + 2 * (q a - p a) + 9 * ε < L) :
      Tendsto (fun R => read i j ν (taken true L ε p ++ taken false L ε q) R -
        4 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹) atTop (𝓝 0) := by
    set t := q a - p a with htdef
    have ht0 : 0 < t := by linarith
    have np := norm_nonneg p
    have nq := norm_nonneg q
    have hL1 : 1 ≤ L := by
      have : (0:ℝ) < L := by linarith
      exact_mod_cast this
    -- one of the two reflected squares
    have square (p q : Space) (t : ℝ) (ht : 32 * ε < |t|) (hq : q a = p a + t)
        (hp : ‖p‖ + |t| + 9 * ε < L) (hg : ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
          gap i j ν L ε p (slide p a t) R ≤ η) (hs : ‖p - slide p a t‖ = |t|)
        (h0 : ∀ᶠ R in atTop, 0 ≤ echo ν (.axis a) (between a p q R)
          (combination i j ν R (gapWord i j ν L ε p R))) :
        Tendsto (fun R => echo ν (.axis a) (between a p q R)
          (combination i j ν R (gapWord i j ν L ε p R))) atTop (𝓝 0) := by
      have hq' : ‖slide p a t‖ ≤ ‖p‖ + |t| := by
        have := norm_le_norm_add_norm_sub' (slide p a t) p
        rwa [norm_sub_rev,hs] at this
      have h1 := echo_gap hb hp' hε hL1 (slide_image p a t) (by rw [hs]; linarith)
        (by linarith [abs_nonneg t]) (by linarith)
      have e1 (R : ℕ) : between a p (slide p a t) R = between a p q R := by
        simp only [between,corner,slide_self,hq]
      simp only [e1] at h1
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [h0,hg (η / 4) (by positivity),h1.eventually_le_const
        (by positivity : 0 < η / 4)] with R g0 g1 g2
      rw [Real.dist_eq,sub_zero,abs_of_nonneg g0]
      linarith
    have hr := (Growth.reflected h).1
    have hside : ∀ᶠ R : ℕ in atTop, (∀ x ∈ sites (residueWord L ε p R), 2 * x a ≤ between a p q R) ∧
        ∀ x ∈ sites (residueWord L ε q R), between a p q R ≤ 2 * x a := by
      filter_upwards [half_small hε,tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / ε)] with R hR hR2
      have hR' : (0:ℝ) < R := by exact_mod_cast hR.1
      have hR3 : 4 ≤ ε * R := by rwa [div_le_iff₀' hε] at hR2
      have k1 := abs_le.mp (corner_coord hR.1 p a)
      have k2 := abs_le.mp (corner_coord hR.1 q a)
      have k3 : 32 * ε * R ≤ (q a - p a) * R := by gcongr
      refine ⟨fun x hx => ?_,fun x hx => ?_⟩
      · have k4 := abs_le.mp (gap_sites hε hR.1 (by linarith [hR.2]) hx a)
        have : (2:ℝ) * x a ≤ (between a p q R : ℤ) := by
          rw [between,Int.cast_add]
          linarith
        exact_mod_cast this
      · have k4 := abs_le.mp (gap_sites hε hR.1 (by linarith [hR.2]) hx a)
        have : ((between a p q R : ℤ) : ℝ) ≤ 2 * x a := by
          rw [between,Int.cast_add]
          linarith
        exact_mod_cast this
    have hcont (p : Space) (R : ℕ) := continuous_combination i j ν R (gapWord i j ν L ε p R)
    have n1 : ∀ᶠ R in atTop, 0 ≤ echo ν (.axis a) (between a p q R)
        (combination i j ν R (gapWord i j ν L ε p R)) := hside.mono fun R hR =>
      complex_nonneg hr (.axis a) (sites_finite _) (.inl fun x hx => by simpa using hR.1 x hx)
        (hcont p R) (gap_local L ε p R)
    have n2 : ∀ᶠ R in atTop, 0 ≤ echo ν (.axis a) (between a q p R)
        (combination i j ν R (gapWord i j ν L ε q R)) := hside.mono fun R hR => by
      have e : between a q p R = between a p q R := add_comm _ _
      rw [e]
      exact complex_nonneg hr (.axis a) (sites_finite _) (.inr fun x hx => by simpa using hR.2 x hx)
        (hcont q R) (gap_local L ε q R)
    have s1 := square p q t (by rwa [abs_of_pos ht0]) (by rw [htdef]; ring)
      (by rw [abs_of_pos ht0]; linarith) (key p a t ε L hε ht (by linarith))
        (by rw [slide_norm p a ht0.le,abs_of_pos ht0]) n1
    have hback : slide (slide q a (-t)) a t = q := by
      ext l
      by_cases hl : l = a
      · subst hl
        simp [slide]
      · simp [slide,hl]
    have hbn : ‖q - slide q a (-t)‖ = t := by
      have := slide_norm (slide q a (-t)) a ht0.le
      rwa [hback,norm_sub_rev] at this
    have hbq : ‖slide q a (-t)‖ ≤ ‖q‖ + t := by
      have := norm_le_norm_add_norm_sub' (slide q a (-t)) q
      rwa [norm_sub_rev,hbn] at this
    have s2 := square q p (-t) (by rwa [abs_neg,abs_of_pos ht0]) (by rw [htdef]; ring)
      (by rw [abs_neg,abs_of_pos ht0]; linarith) (fun η hη => by
        have := key (slide q a (-t)) a t ε L hε ht (by linarith) η hη
        rw [hback] at this
        exact this.mono fun R hR => by rwa [gap_comm]) (by rw [hbn,abs_neg,abs_of_pos ht0]) n2
    have s3 := s1.mul s2
    rw [mul_zero] at s3
    have s4 : Tendsto (fun R => gap i j ν L ε p q R) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R => gap i j ν L ε p q R ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' (.of_forall fun R => sq_nonneg _) (hside.mono fun R hR => ?_) s3
        have h2 := complex_sq_le hr (.axis a) (le_refl (between a p q R)) (sites_finite _)
          (fun x hx => by simpa using hR.1 x hx) (sites_finite _) (fun x hx => by simpa using hR.2 x hx)
            (hcont p R) (gap_local L ε p R) (hcont q R) (gap_local L ε q R)
        rw [gap_pair] at h2
        have e : between a q p R = between a p q R := add_comm _ _
        rw [e]
        exact h2
      have h2 := h1.sqrt
      simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at h2
      exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h2
    have s5 := gap_limit he hc hp' hε le_rfl hap (L := L) (by linarith) (by linarith)
    have s6 := s4.sub s5
    rw [sub_zero] at s6
    exact s6.congr fun R => by ring
  intro p q r ε L hε hr hap hp hq
  have hr0 : 0 < r := by linarith
  obtain ⟨a,ha⟩ := hap.exists_axis
  let e := min ε (r / 8)
  have he0 : 0 < e := by positivity
  have heε : e ≤ ε := min_le_left _ _
  have her : 8 * e ≤ r := by linarith [min_le_right ε (r / 8)]
  have hd : |p a - q a| ≤ ‖p - q‖ := by
    have := Tensor.abs_apply_le (p - q) a
    rwa [PiLp.sub_apply] at this
  have np := norm_nonneg p
  have nq := norm_nonneg q
  obtain ⟨L',hL'⟩ := exists_nat_gt (‖p‖ + ‖q‖ + 2 * |p a - q a| + 9 * ε)
  have hap' : Apart (8 * e) p q := ⟨hap.1,fun l => (hap.2 l).imp id fun h => by linarith⟩
  have h1 : Tendsto (fun R => link i j ν L' e R p q - 4 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹) atTop
      (𝓝 0) := by
    rcases lt_or_gt_of_ne (show p a ≠ q a from fun h => by
      rw [h,sub_self,abs_zero] at ha
      linarith) with h2 | h2
    · rw [abs_of_neg (sub_neg.mpr h2)] at ha hL'
      exact claim p q a e L' he0 (by linarith) hap' (by linarith)
    · rw [abs_of_pos (sub_pos.mpr h2)] at ha hL'
      have h3 := claim q p a e L' he0 (by linarith) hap'.symm (by linarith)
      refine h3.congr fun R => ?_
      rw [norm_sub_rev]
      change link i j ν L' e R q p - _ = _
      rw [link_comm]
  have h2 := link_change (hf.null h hij) (L := L') he0 heε (by linarith) (by linarith [abs_nonneg (p a - q a)])
    (by linarith [abs_nonneg (p a - q a)] : ‖q‖ + 3 * ε < L')
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  change _ = link i j ν L ε R p q - _
  rw [link_box (L := L) (L' := L') hR hε (by linarith) (by linarith)
    (by linarith [abs_nonneg (p a - q a)]) (by linarith [abs_nonneg (p a - q a)])]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
