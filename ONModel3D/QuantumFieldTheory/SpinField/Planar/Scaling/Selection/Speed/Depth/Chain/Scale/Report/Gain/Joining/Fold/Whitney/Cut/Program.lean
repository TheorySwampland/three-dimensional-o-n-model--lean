module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take finite readings before or after evaluating a signed cut program. The defect is bounded by one tail per product, weighted by actual total variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {α β : Type} {P : Cut.Program α β} {f g : Cut.Slot α β → Direction}
    {n k : ℕ} {K H V Λ : ℝ} {p : Read.Budget k}

def observe (p : Read.Budget k) (f : Cut.Slot α β → Direction) :=
  fun z => Read.value k p.t (f z)

def Sized (P : Cut.Program α β) (p : Read.Budget k) (f : Cut.Slot α β → Direction) (K : ℝ) :=
  ∀ i, ∀ z ∈ P.factors i, testNorm k p.radius (f z) ≤ K^Cut.length z

theorem piece (h : P.Budget n V) (hK : 1 ≤ K) (hf : Sized P p f K) (i : P.I) :
    |Read.value k p.t (∏ j, f (P.item i j)) - ∏ j, observe p f (P.item i j)| ≤
      p.E*(3*K)^(n+1) := by
  have hx := WordJet.read_product (N := realNorm) (by simp) p.wide p.trunc p.cheap
    univ (fun j => PowerSeries.rescale p.t (f (P.item i j)))
    (fun j => observe p f (P.item i j)) (fun j => K^Cut.length (P.item i j))
    (fun j _ => (Read.norm k p.R p.t _).trans_le (hf i _ (P.item_mem i j)))
    (fun _ _ => by rw [observe,Read.value,sub_self,map_zero]; exact p.error)
  rw [← map_prod,realNorm_eq,abs_sub_comm] at hx
  have hk := zero_le_one.trans hK
  refine hx.trans (mul_le_mul p.relative ?_
    (prod_nonneg (fun _ _ => by positivity)) p.nonneg)
  have h₀ : 1 ≤ 3*K := one_le_mul_of_one_le_of_one_le (by norm_num) hK
  refine le_trans (b := ∏ j, (3*K)^Cut.length (P.item i j)) ?_ ?_
  · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    have hn : 1 ≤ Cut.length (P.item i j) := by cases P.item i j <;> simp [Cut.length]
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.ne_of_gt hn)) (pow_nonneg hk _))
    linarith only [one_le_pow₀ hK (n := Cut.length (P.item i j))]
  rw [prod_pow_eq_pow_sum,P.size_eq]
  exact pow_le_pow_right₀ h₀ (Nat.succ_le_succ (h.count i))

theorem defect (h : P.Budget n V) (hK : 1 ≤ K) (hf : Sized P p f K) :
    |Read.value k p.t (P.finish C f) - P.finish (RingHom.id ℝ) (observe p f)| ≤
      V*(p.E*(3*K)^(n+1)) := by
  have hk := zero_le_one.trans hK
  have he := p.nonneg
  have hh := Cut.Program.sum_bound (N := realNorm) (c := RingHom.id ℝ) h
    (fun x => realNorm_eq x) (by positivity : 0 ≤ p.E*(3*K)^(n+1)) (piece h hK hf)
  rw [Cut.Program.finish_eq_sum,Cut.Program.finish_eq_sum,Read.sum,← sum_sub_distrib]
  simp only [Read.scalar,RingHom.id_apply,← mul_sub]
  exact hh

theorem finish (h : P.Paid Λ (3*K) H) (hK : 1 ≤ K)
    (hf : ∀ i, ∀ z ∈ P.factors i, testNorm k p.radius (f z) ≤ K^Cut.length z ∧
      testNorm k p.radius (g z) ≤ K^Cut.length z ∧
      |Read.value k p.t (f z)-Read.value k p.t (g z)| ≤ p.E*K^Cut.length z) :
    |Read.value k p.t (P.finish C f) - Read.value k p.t (P.finish C g)| ≤
      3*p.E*exp (H*Λ) := by
  obtain ⟨n,V,hb,hv⟩ := h
  have h₀ := zero_le_one.trans hK
  have h₁ := defect hb hK (p := p) (f := f) (fun i z hz => (hf i z hz).1)
  have h₂ := defect hb hK (p := p) (f := g) (fun i z hz => (hf i z hz).2.1)
  have h₃ := Cut.Program.finish_change (N := realNorm) (c := RingHom.id ℝ) hb
    (f := observe p f) (g := observe p g) (fun x => realNorm_eq x) hK p.nonneg (fun i z hz =>
    ⟨(Read.bound p.wide k p.t _).trans (hf i z hz).1,
      (Read.bound p.wide k p.t _).trans (hf i z hz).2.1,(hf i z hz).2.2⟩)
  rw [realNorm_eq] at h₃
  rw [abs_sub_comm] at h₂
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 2*K ≤ 3*K by linarith only [h₀]) _) p.nonneg)
    (P.variation_nonneg.trans hb.signed))
  have hh := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₄)) h₂)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at hh
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hv p.nonneg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
