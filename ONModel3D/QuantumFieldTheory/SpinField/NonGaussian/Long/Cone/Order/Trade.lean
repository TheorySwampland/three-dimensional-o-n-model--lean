module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Exchange

/-! The exchange of the terminal window along a sequence. Both ordered readings agree up to a vanishing error, for every prefix and every start weight with the stated inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h k κ φ ψ : Space → ℝ} {α ρ η : ℝ}
  {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

theorem Medium.read_mono (M : Medium) {σ : M.I → ℝ≥0∞} (l : List (Space → ℝ))
    (h : ∀ x, f x ≤ k x) : M.read σ l f ≤ M.read σ l k :=
  mass_mono _ M.nonneg fun _ _ _ _ => Finset.sum_le_sum fun _ _ =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (h _)) _

/-- The reading of an arbitrary list of weights towards a window. -/
def Medium.tell (M : Medium) (σ : M.I → ℝ≥0∞) (L : List (M.I → ℝ≥0∞)) (f : Space → ℝ) : ℝ≥0∞ :=
  load M.graph σ L (M.raw f) M.q

/-- The weights of the list L lie below the clocks of the windows l. -/
def Medium.Under (M : Medium) (L : List (M.I → ℝ≥0∞)) (l : List (Space → ℝ)) : Prop :=
  List.Forall₂ (· ≤ ·) L (l.map M.mark)

theorem Medium.Under.refl (M : Medium) (l : List (Space → ℝ)) : M.Under (l.map M.mark) l :=
  List.forall₂_same.mpr fun _ _ => le_rfl

theorem Medium.Under.append {M : Medium} {L N : List (M.I → ℝ≥0∞)} (h : M.Under L l)
    (k : M.Under N m) : M.Under (L ++ N) (l ++ m) := by
  rw [Medium.Under,List.map_append]
  exact List.rel_append h k

theorem Medium.Under.tell {M : Medium} {σ : M.I → ℝ≥0∞} {L : List (M.I → ℝ≥0∞)} (h : M.Under L l)
    (f : Space → ℝ) : M.tell σ L f ≤ M.read σ l f := mass_under _ M.nonneg h

/-- The exchange of the last window, with an error which vanishes along the sequence. The prefix may
be any list of weights below the given windows. -/
theorem Start.swap (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hκ : Base κ ρ) (hl : Windows l ρ) (hφ : Window φ ρ) (hf : Window f ρ)
    {L : ∀ i, List ((M i).I → ℝ≥0∞)} (hL : ∀ i, (M i).Under (L i) l) :
    Below 𝒰 (fun i => (M i).tell (σ i) (L i ++ [(M i).mark φ]) f)
      (fun i => (M i).tell (σ i) (L i ++ [(M i).mark (trade G κ f φ)]) κ) ∧
    Below 𝒰 (fun i => (M i).tell (σ i) (L i ++ [(M i).mark (trade G κ f φ)]) κ)
      (fun i => (M i).tell (σ i) (L i ++ [(M i).mark φ]) f) := by
  obtain ⟨C,hC,hc⟩ := hσ.bounded (l ++ [φ]) κ (hl.append (.single hφ)) hκ.window
  obtain ⟨D,hD,hd⟩ := hσ.bounded l φ hl hφ
  have hw := hκ.trade_window hG hφ hf.continuous (Window.compact hf) hf.nonneg
  have hCD : C + D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC,hD⟩
  have hcd : ∀ᶠ i in 𝒰, (M i).tell (σ i) (L i ++ [(M i).mark φ]) κ + (M i).tell (σ i) (L i) φ ≤
      C + D := by
    filter_upwards [hc,hd] with i h₁ h₂
    exact add_le_add ((((hL i).append (.refl _ [φ])).tell κ).trans h₁) (((hL i).tell φ).trans h₂)
  have hpart (ψ τ : ∀ i, (M i).I → ℝ≥0∞) (B : ∀ i, ((M i).I → ℝ) → Set (M i).I)
      (h : Below 𝒰 (fun i => part (M i).graph (σ i) (l.map (M i).mark) (ψ i) (τ i) (B i) (M i).q)
        fun _ => 0) :
      Below 𝒰 (fun i => part (M i).graph (σ i) (L i) (ψ i) (τ i) (B i) (M i).q) fun _ => 0 :=
    Below.trans (.of_le (.of_forall fun i => mass_under _ (M i).nonneg (hL i))) h
  constructor
  · refine .absorb hCD hcd fun ε hε _ => ?_
    obtain ⟨η,hη,hn⟩ := hκ.near hG hα hφ hf hε
    refine .drop (.of_forall fun i => ?_)
      (hpart _ _ _ (hσ.far_ahead hM hl hφ hf hκ.window hf hη))
    exact load_compare _ (M i).nonneg fun r u y hr _ hy => (hn (M i) r u y hr hy).1
  · refine .absorb hCD hcd fun ε hε _ => ?_
    obtain ⟨η,hη,hn⟩ := hκ.near hG hα hφ hf hε
    refine .drop (.of_forall fun i => ?_)
      (hpart _ _ _ (hσ.far_ahead hM hl hw hκ.window hκ.window hf hη))
    exact load_compare _ (M i).nonneg fun r u y hr _ hy => (hn (M i) r u y hr hy).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
