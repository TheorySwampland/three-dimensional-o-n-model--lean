module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Limit

/-! A uniform normalized estimate from the actual finite graph rates.
The two lower thresholds allow room for the smallest trial and for
the enlarged local reference required around every wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open Filter MeasureTheory StatisticalMechanics LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

structure Graph (ν π : State) (x : Site) (l d : ℕ) (K A B : ℝ)
    (F : Fin 2 → Ω → ℝ) (M : ℝ) : Prop where
  update : Updates betaChi (move x (box d)) π
  magnetic : FirstRate ν x l d K
  harmonic : SecondRate ν x l d K
  moments : ∃ μ, FreeReference ν μ (move x (box d)) ∧ EvenBounds ν μ π x l d 2 A B ∧
    ∀ j, Size μ π (F j) M

variable {ν π : State} {l q t b : ℕ} {α C M K A B ε : ℝ} {x : Site} {F : Fin 2 → Ω → ℝ}

theorem cell (a : Growth ν α C) (hK : 0 ≤ K) (hl : 1 ≤ l)
    (hq : 2 ≤ q) (hC : 16*K^2*C ≤ q)
    (hf : VectorTest (move x (box l)) F) (hz : response betaChi (move x (box (t*l))) F = 0)
    (hg : ∀ u, q ≤ u → u ≤ t →
      Graph ν π x l (u*l) K A B F (scale ν l b M)) :
    Cell ν π x l b q t M (price A B C K) K F := by
  refine ⟨hf,hz,fun u hu ht => ?_⟩
  have h := hg u hu ht
  obtain ⟨μ,hr,he,hs⟩ := h.moments
  have hd : l ≤ u*l := Nat.le_mul_of_pos_left _ (by omega)
  have hh : 16*K^2*C ≤ ((u*l:ℕ):ℝ)/l := by
    have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne']
    exact hC.trans (Nat.cast_le.mpr hu)
  exact ⟨μ,of_rates a hl hd hr h.update hK hh h.magnetic h.harmonic he,hs⟩

theorem sum_of_rates (a : Growth ν α C) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (he : 0 < ε) (W : ℝ) (Q R : ℕ) :
    ∃ q N : ℕ, Q < q ∧ R < N ∧ ∀ᶠ m : ℕ in atTop,
      let b := width m
      let t := b/N
      q ≤ t ∧ t ≤ b ∧
      ∀ {π : State} {l : ℕ} {o : Site} {F : Site → Fin 2 → Ω → ℝ} {w : Site → ℝ},
        1 ≤ l →
        (∀ i ∈ box m, VectorTest (move (center o l i) (box l)) (F i)) →
        (∀ i ∈ box m, response betaChi (move (center o l i) (box (t*l))) (F i) = 0) →
        (∀ i ∈ box m, ∀ u, q ≤ u → u ≤ t →
          Graph ν π (center o l i) l (u*l) K A B (F i) (scale ν l b M)) →
        (∀ i ∈ box m, |w i| ≤ W/(b:ℝ)^3) → ∀ j : Fin 2,
        (∫ σ, blend (box m) w (fun i => F i j) σ ^ 2 ∂π.toMeasure) ≤ ε := by
  obtain ⟨q,hq,h₁,h₂⟩ := ((eventually_gt_atTop Q).and ((eventually_ge_atTop 2).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (16*K^2*C)))).exists
  have hp : 0 ≤ price A B C K := factor_nonneg hA hB hK
  obtain ⟨N,hN,ht⟩ := total_small C K W q R hM hp a.pos he
  refine ⟨q,N,hq,hN,?_⟩
  filter_upwards [ht] with m hm
  refine ⟨hm.1,hm.2.1,?_⟩
  intro π l o F w hl hf hz hg hw j
  exact (block_sum (o := o) a hM hp hl h₁ hm.1 hm.2.1
    (fun i hi => cell a hK hl h₁ h₂ (hf i hi) (hz i hi) (hg i hi)) hw j).trans hm.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
