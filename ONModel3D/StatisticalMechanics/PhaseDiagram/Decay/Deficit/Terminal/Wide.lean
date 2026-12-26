module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Quantity

/-! Screen all moments on an interval in the enlarged set of coordinates, including the
segment before any reports. Powers of the order are independent of the polynomial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory ProbabilityTheory Finset Report Screen Filter

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem wide_screen (h : Setting β ν i j) : WideScreen i j ν := by
  intro A hA
  have hA₀ := zero_lt_one.trans_le hA
  let ε := 1/(4000*A)
  have hε : 0 < ε := by unfold ε; positivity
  have he : A*ε = 1/4000 := by unfold ε; field_simp
  have hε' : ε ≤ 1/4000 := by nlinarith
  refine ⟨1/2000,by norm_num,ε,hε,by linarith,fun γ hγ => ?_⟩
  have hγ₀ := lt_min hγ one_pos
  let D := (8*A+2) / min γ 1
  have hD : D * min γ 1 = 8*A+2 := div_mul_cancel₀ _ hγ₀.ne'
  have hD₀ : 0 < D := by unfold D; positivity
  refine ⟨D,hD₀.le,ε,hε,fun d hd η hη hη' C₀ c C _ => ?_⟩
  obtain ⟨Cs,hCs,R₀,hs⟩ := scaled_box h hη (by linarith) C₀
  obtain ⟨Ce,hCe,en⟩ := engine
  have hd₀ := hA₀.trans_le hd
  have hs₀ := zero_lt_one.trans_le hCs
  have he₀ := zero_lt_one.trans_le hCe
  let Cc := 4 * (max C 0 + 1)
  have hc₀ : 0 < Cc := by have := le_max_right C 0; unfold Cc; positivity
  have hl := (late_choice hA Ce (Cs*d) Cc he₀.le).and
    ((late_log (d^2) hA₀).and ((late_log d (by norm_num : (0:ℝ) < 1/200)).and
      (late_power 2 (by linarith : -D < 0))))
  obtain ⟨r₀,hr₀⟩ := hl.exists_forall_of_atTop
  refine ⟨r₀,R₀,fun R hR hrec r hr s w τ _ _ _ _ hτ hτ' K m P step hm hP p a b ha
    S hS I _ B vec layer width side hB hw hco => ?_⟩
  obtain ⟨hch,hlog,hB',hshort⟩ := hr₀ r hr
  rw [Real.rpow_zero] at hshort
  obtain ⟨hR₁,hS₀⟩ := hs R hR hrec
  have hr₁ := hch.one
  have hrpos := zero_lt_one.trans_le hr₁
  have hcard := wide_card hA hd hε.le (by linarith) hr₁ hco hB hw hlog
  have hB₀ := hB.trans hB'
  have hsd := mul_pos hs₀ hd₀
  obtain ⟨hsize₁,hsize₂⟩ := size_budget hA hch hcard
  obtain ⟨hloss₁,hloss₂⟩ := loss_budget hA hCe hsd hc₀ hch hcard hB₀
  let T := S ∪ slab s w R
  have hST : S ⊆ T := subset_union_left
  have hPT : slab s w R ⊆ T := subset_union_right
  let P' := liftProtocol P hPT
  let V (u : I) (x : ↥S) := vec u x / √(unit i j ν R)
  let W (u : I) := pad T (V u)
  have hW := scaled_pad hST (hS₀ p S hS r d ε B I vec layer width side (hA.trans hd) hco)
    (le_mul_of_one_le_right hs₀.le (hA.trans hd))
  have hq := signal_bounded h T
  have hc := (signal_bounded h (slab s w R)).regular ν.toMeasure
  have heq : coarse i j ν R vec = coordinate (signal i j T) W :=
    (coarse_coordinate vec).trans (coordinate_pad hST V).symm
  have hclock (u : I) (l : ℕ) (hl : a ≤ l) (hl' : l ≤ b) (ξ : Record K) :=
    ha.change hc hP hτ.le hτ' hγ (fun k x y ξ => signal_cov_nonneg h P k x y ξ)
      hR₁ hrpos hshort hm ((tame_coordinate hq W u).memLp 2) hl hl' ξ
  have hpow : ((r:ℝ)^(-D))^(min γ 1) = (r:ℝ)^(-(8*A+2)) := by
    rw [← Real.rpow_mul hrpos.le,neg_mul,hD]
  simp_rw [hpow] at hclock

  have hlev : 1 ≤ level r := Real.one_le_rpow hr₁ (by norm_num)
  have hh (l : Fin K) (hl : l.val < b) : Measurable[past N p] (signal i j T (P'.site l)) :=
    signal_past _ (ha.behind l hl)
  obtain ⟨ζ,hζ,h01,hknown,hlost,hmom⟩ := en P' (signal i j T) ν.toMeasure
    (condExpKernel ν.toMeasure (past N p)) hq (correlated_signal h T) (past_mirror ν p)
    a b ha.range.1 ha.range.2 hh B layer W _ _ (Cs*d) (level r)
    (Cc * (r:ℝ)^(-(8*A+2))) ((r:ℝ)^(-(4*A))) ((r:ℝ)^(8*A)) (300*((r:ℝ)^(8*A))^2)⁻¹
    ((r:ℝ)^(0.26:ℝ)) ((r:ℝ)^(0.51:ℝ)) (tolerance Ce A r) ⌈level r⌉₊ (4*r)
    hsd hW hlev (hcard.trans hch.exp) (by positivity) (by positivity)
    (Nat.one_le_ceil_iff.mpr (by linarith)) hsize₁ (Real.one_le_rpow hr₁ (by positivity))
    hsize₂ (by positivity) (le_of_eq (by field_simp)) (Real.one_le_rpow hr₁ (by norm_num))
    (by positivity) (scale_budget hA hd hε hη hη' he hR₁ hco hw he₀ hs₀ hch)
    (layer_budget hB₀) hclock hloss₁ hloss₂
  refine ⟨ζ,h01,hζ,fun σ => hknown.comp fun f => f σ,?_,fun ξ l hl hl' k hk hk' => ?_⟩
  · refine hlost.trans ?_
    rw [inv_inv]
    exact hch.lost
  have hpred (u : I) := predict_expected (R := R) (i := i) (j := j) (ν := ν) vec p u
    (by rw [heq]; exact (tame_coordinate hq W u).integrable)
  simp only [heq] at hpred ⊢
  refine (pair_version hpred ζ _ k).trans_le ((hmom ξ l hl hl' k hk hk').trans ?_)
  rw [Real.rpow_mul hrpos.le]
  have ht : ((r:ℝ)^(0.53:ℝ))^(2*(k:ℝ)) = ((r:ℝ)^(0.53:ℝ))^(2*k) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [ht]
  exact pow_le_pow_left₀ (by positivity) hch.final _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
