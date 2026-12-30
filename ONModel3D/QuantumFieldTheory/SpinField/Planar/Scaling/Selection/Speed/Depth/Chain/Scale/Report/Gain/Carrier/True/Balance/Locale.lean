module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Insertion

/-! Translate an insertion to the origin before restricting the
observations to a neighborhood, or remove a distant central region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

open Critical.Cut (box_subset)
variable {m n N s : ℕ} {v z : Site} {h : move z W ⊆ V}

variable {d D : ℝ} {p : Marginals F}

theorem InteriorCost.root (hs : InteriorCost p K d D)
    (hn : 4 ≤ n) (hN : n ≤ N) (hu : box n ⊆ U) (hv : U ⊆ box N) (S : Finset Site) :
    (tape (p N) K).mean (fun x =>
      |insertion (page K) (p N) U 0 S x - insertion (page K) (p N) (box n) 0 S x|) ≤
      2*D*exp (-(d*n)) := by
  have h₀ : (0:Site) ∈ box 0 := by simp [Critical.mem_box_norm]
  have ha (T : Finset Site) : (0:Site) ∉ T \ box 0 := fun hx => (mem_sdiff.mp hx).2 h₀
  have he := hs.around (m := 0) (by omega) hn hN hu hv 0 S
  simp only [page_absent (ha _),sub_zero] at he
  exact he

theorem InteriorCost.far (hs : InteriorCost p K d D) (hd : 0 ≤ d) (hD : 0 ≤ D) (hn : 16 ≤ s)
    (hv : v ∈ box N) (h : v ∉ box (2*s)) (S : Finset Site) :
    (tape (p N) K).mean (fun x =>
      |insertion (page K) (p N) (box N) v S x - insertion (page K) (p N) (box N \ box s) v S x|) ≤
      2*D*exp (-(d*s)) := by
  have hN : 2*s ≤ N := le_of_not_gt fun he => h (box_subset he.le hv)
  have ha : v ∉ box (2*s) \ box s := fun hx => h (mem_sdiff.mp hx).1
  have he := hs.around (m := s) le_rfl (by omega) hN (box_subset hN) subset_rfl v S
  simp only [page_absent h,page_absent ha,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hd))) (mul_nonneg zero_le_two hD))

theorem Image.move_insertCost {p : Law (↥V → F)} {q : Law (↥W → F)}
    (hp : Image p q (crop h)) (K : F → Law C) (x : ↥V → F × C)
    (hu : U ⊆ W) (v : Site) (S : Finset Site) :
    insertion (page K) q U v S (crop h x) =
      insertion (page K) p (move z U) (z+v) (move z S) x := by
  unfold insertion insertCost
  rw [← hp.subpage K x hu S,← hp.subpage K x hu (insert v S),move_insert]

theorem InteriorCost.near (hs : InteriorCost p K d D) (hp : Coherent p) (hn : 4 ≤ s)
    (hsN : s ≤ N) (hv : v ∈ box N) (hw : move v (box s) ⊆ box N) (S : Finset Site) :
    (tape (p N) K).mean (fun x =>
      |insertion (page K) (p N) (box N) v S x -
        insertion (page K) (p N) (move v (box s)) v S x|) ≤
      2*D*exp (-(d*s)) := by
  have hN : move (-v) (box N) ⊆ box (N+N) := move_inside (neg_inside hv) le_rfl
  have he := hs.root hn (by omega : s ≤ N+N) (inside_back hw) hN (move (-v) S)
  rw [← ((hp hN).tape_crop K).mean]
  simp only [(hp hN).move_insertCost K _ (Subset.refl (box N)),
    (hp hN).move_insertCost K _ hw,neg_add_cancel,move_back]
  exact he

def LocalEntries (G : Book F C) (p : Law (Word F N)) (K : F → Law C) (d D : ℝ) : Prop :=
  ∀ {s v W}, Window N s v W → ∀ S : Finset Site, (tape p K).mean (fun x =>
    |insertion G p (box N) v S x - insertion G p W v S x|) ≤ D*exp (-(d*s))

theorem InteriorCost.entries (hs : InteriorCost p K d D) (hp : Coherent p)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (N : ℕ) : LocalEntries (page K) (p N) K d (2*D) := by
  intro s v W hw S
  obtain ⟨hn,hsN,_,hv,hW,he⟩ := hw
  have h := hW hv
  rcases he with rfl | ⟨rfl,ht⟩
  · exact hs.near hp (by omega) hsN h hW S
  exact hs.far hd hD hn h ht S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
