module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee.Price

/-! All common-frame hypotheses and the full auxiliary-position price on wide blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee

open Finset

variable {n d m J a : ℕ} {b X Z ε c L Y ρ : ℝ}

open Cumulant (initial branch)
open Cumulant.Model (Param Large choice)
open Merge (Levels scale width errors)
open Signed (terminal)

variable {ι : Type} [Fintype ι] {D : Finset (Finset (Option ι))}

open Signed (Track)
open Merge (Region Offset Wide)
open Cumulant (Family Near Reach cost)
open Cumulant.Count (fullPrice)

variable [DecidableEq ι] {𝒰 : Type} {T : Track ι 𝒰}

/-- A uniform family of physical regions and auxiliary positions. -/
structure Compatible (T : Track ι 𝒰) (M L : ℝ) (J : ℕ) : Prop where
  region : ∀ u, Region M L (T.x u) (T.L u)
  offset : ∀ u, Offset L (T.x u) T.y (T.L u)
  fixed : ∀ u, ∀ a ∉ T.H, T.x u a = T.x T.origin a
  far : ∀ a ∈ T.H, ∀ b, a ≠ b → 1 ≤ J → ¬ Near (M^J) (T.y a) (T.y b)

theorem Compatible.setup {P : Param} (h : Compatible T P.M P.L P.J)
    (hp : P.Fits) (he : P.ε ≤ 1/4) (hj : Levels P.M P.L P.J) : T.Setup P := by
  refine ⟨fun u => (h.region u).groups hp he hj,
    fun u => (h.region u).align (h.offset u) hp he hj,h.fixed,?_⟩
  intro l hl a ha b hab hn
  obtain ⟨hl₁,hl₂⟩ := mem_Icc.1 hl
  exact h.far a ha b hab (hl₁.trans hl₂) fun c => (hn c).trans (pow_le_pow_right₀ hj.base.le hl₂)

theorem weight_cost {P : Param} (hp : P.Fits) (hj : Levels P.M P.L P.J)
    (hm : 15 ≤ (P.M:ℝ)) (hl : 1 ≤ P.L) (hε : P.ε = 1/10^6) (hρ : P.ρ ≤ 1.0001)
    (hd : Fintype.card ι ≤ P.d) {y : ι → Site}
    (hD : Family D) (hn : ∀ B ∈ D, none ∉ B) (hc : ∀ a, ∃ B ∈ D, some a ∈ B)
    (hw : Wide P.M P.J y D) (t : ℕ) (s : Cumulant.State ι)
    (he : Reach (Cumulant.Model.frame P y ∅) 0 P.J (initial D) t s) :
    cost P.M P.L P.ρ P.ε P.J t s ≤ (P.M:ℝ)^(50*Fintype.card ι) * fullPrice P.L y := by
  have hd' : (Fintype.card ι:ℝ) ≤ P.M := by
    exact_mod_cast (show Fintype.card ι ≤ P.M by have := hp.label; omega)
  have he' : Cumulant.Model.frame P y ∅ = Merge.auxiliary P.M P.L y := by
    unfold Cumulant.Model.frame Merge.auxiliary Cumulant.Count.fullFrame Cumulant.Count.gap Param.gap Param.ratio
    rw [hε]
  rw [he'] at he
  rw [hε]
  exact Merge.charge hm hd' hp.ρ hρ hl hj hD hn hc hw he

theorem total_cost {P : Param} (hM : (P.M:ℝ) = (n:ℝ)^20) (m : ℕ) (z y : ℝ) :
    (n:ℝ)^(2493*m) * y^m * ((P.M:ℝ)^(50*m)*z) * gain n d b X =
      (n:ℝ)^(3493*m) * y^m * z * gain n d b X := by
  rw [hM, ← pow_mul, show 3493*m = 2493*m + 20*(50*m) by ring, pow_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee
end
