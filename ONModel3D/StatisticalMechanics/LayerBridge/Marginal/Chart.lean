module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Linear
public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Many
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Windows
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Torus

/-! Apply the pinning comparison to one window and all other selected
windows, then extend from the two peaks to arbitrary projected tests.
See os/vector/patch.md, lines 58–67. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter
open scoped Topology

open MeasureTheory LeeYang Capacity PhaseDiagram LayerChain Strip

variable {K T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {a j : Fin N} {β : ℝ} {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ}
    {F G : (T → Spin N) → ℝ}

omit [Fintype T] [AddCommGroup T] in
private theorem scaled_nonneg (S : Finset T) {d : ℝ} (hd : 0 ≤ d) (x : T) :
    0 ≤ d * indicator S x := mul_nonneg hd (ite_nonneg zero_le_one le_rfl)

theorem compare_peaks (h : Chart p k L w t) (hβ : 0 ≤ β) (haj : a ≠ j)
    {b : K} {S : Finset K} (hb : b ∉ S)
    {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (σ τ : T → Spin N) :
    Comparable (fun z => β * torusEnergy p z) (price j β w * (face k L).card)
      (peak a j (region p k L (t b) (w+1)) d σ) (peak a j (others p k L w t S) d' τ) := by
  have hw := h.pos
  let z (i : T) (l : Fin N) := (σ i).val l
  let z' (i : T) (l : Fin N) := (τ i).val l
  have h₁ := window_separates h hb (u := 2*w) (by omega) (by omega) a j z z' d d'
  have h₂ := window_separates h hb (u := 4*w) (by omega) le_rfl a j z z' d d'
  have hu := allowed_penalty a j (scaled_nonneg (region p k L (t b) (w+1)) hd) z
  have hv := allowed_penalty a j (scaled_nonneg (others p k L w t S) hd') z'
  have hc : Continuous (fun z : T → Spin N => β * torusEnergy p z) :=
    (continuous_torusEnergy N p).const_mul _
  exact comparable_of_ratio hc hu.admits.1 hv.admits.1 (torus_ratio h b hβ haj hu hv
    (fixed_penalty _ _ _ _) (fixed_penalty _ _ _ _) h₁ h₂)

theorem compare_observed (h : Chart p k L w t) (hβ : 0 ≤ β) (haj : a ≠ j)
    {b : K} {S : Finset K} (hb : b ∉ S)
    (hF : Continuous F) (hf : ∀ σ, 0 ≤ F σ) (ho : Observed a j (region p k L (t b) (w+1)) F)
    (hG : Continuous G) (hg : ∀ σ, 0 ≤ G σ) (hp : Observed a j (others p k L w t S) G) :
    Comparable (fun z => β * torusEnergy p z) (price j β w * (face k L).card) F G :=
  comparable_of_peaks haj ((continuous_torusEnergy N p).const_mul β) hF hf ho hG hg hp
    (fun _ _ hd hd' => compare_peaks h hβ haj hb hd hd')

omit [Fintype T] in
theorem observed_prod {F : K → (T → Spin N) → ℝ}
    (ho : ∀ b, Observed a j (region p k L (t b) (w+1)) (F b)) (S : Finset K) :
    Observed a j (others p k L w t S) (fun σ => ∏ b ∈ S, F b σ) := by
  intro σ τ he
  refine Finset.prod_congr rfl fun b hb => ho b σ τ fun i hi => he i ?_
  exact Finset.mem_biUnion.mpr ⟨b,hb,hi⟩

theorem compare_all (h : Chart p k L w t) (hβ : 0 ≤ β) (haj : a ≠ j)
    {F : K → (T → Spin N) → ℝ} (hF : ∀ b, Continuous (F b)) (hf : ∀ b σ, 0 ≤ F b σ)
    (ho : ∀ b, Observed a j (region p k L (t b) (w+1)) (F b)) (S : Finset K) :
    let c := (S.card:ℝ) * (price j β w * (face k L).card)
    let μ := (torusLaw N β p).toMeasure
    let z := ∏ b ∈ S, ∫ σ, F b σ ∂μ
    Real.exp (-c) * z ≤ (∫ σ, ∏ b ∈ S, F b σ ∂μ) ∧
      (∫ σ, ∏ b ∈ S, F b σ ∂μ) ≤ Real.exp c * z := by
  have hc : Continuous (fun z : T → Spin N => β * torusEnergy p z) :=
    (continuous_torusEnergy N p).const_mul _
  have he := mean_prod_bounds hc (mul_nonneg (price_nonneg j hβ w)
    (Nat.cast_nonneg (face k L).card)) hf
    (fun b R hb => compare_observed h hβ haj hb (hF b) (hf b) (ho b)
      (continuous_finsetProd R fun i _ => hF i) (fun σ => Finset.prod_nonneg fun i _ => hf i σ)
      (observed_prod ho R)) S
  dsimp only
  simp only [integral_torusLaw]
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
