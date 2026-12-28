module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Paste

/-! Joining one live crossing choice. All consumed labels are thermal.
As some labels remain, each detached cumulant has order at most m.
The root of the joined tree carries the channel of the full set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Induction (Diameter fee)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K n m k : ℕ} {x : I → LatticeBond} {z : I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}
  {g : I → I} {p : Choice I} {A : Finset I} {r : I → ℝ}
  {a W D G L B η : ℝ}

omit [DecidablePred q] in
private theorem proper (hi : Fintype.card I = m+1)
    (hl : (leftover g p.1).Nonempty) (hA : A ∈ p.2.parts) : A.card ≤ m := by
  obtain ⟨S,hS⟩ := hl
  obtain ⟨hn,u,he⟩ := mem_leftover.mp hS
  obtain ⟨i,hi'⟩ := ne_empty_iff_nonempty.mp hn
  rw [← he] at hi'
  have hsub : A ⊆ univ.erase i := fun j hj => mem_erase.mpr
    ⟨fun h => (mem_residual.mp hi').1 (h ▸ p.2.subset hA hj),mem_univ _⟩
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem (mem_univ _),card_univ,hi,Nat.succ_sub_one]

theorem stitch [Nonempty I] (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hR : 0 < R) (hk : 0 < k) (hη : 0 < η)
    (hn : 0 < n) (hd : Diameter x D) (hdn : D ≤ n)
    (hm : 0 < m) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hs : Separated m B η x r g)
    (hw : Control ν a W) (hL : 0 ≤ L) (h : Low ν T M R m a L)
    (hv : Valid g q K p) (hl : (leftover g p.1).Nonempty) (hg : 0 ≤ G)
    (hp : ∃ t : Finset I → Cumulant.Tree I, (∀ A ∈ leftover g p.1, (t A).Fits A) ∧
      prediction (piece ν T M R K x q flag j z g p.1) n ≤
        ∏ A ∈ leftover g p.1, G^A.card * (t A).product R a x A *
          price ν R n (legs q flag A)) :
    ∃ u : Cumulant.Tree I, u.Fits univ ∧
      |coeff ν T M R x p| * prediction (piece ν T M R K x q flag j z g p.1) n ≤
        (max (fee k η a L) (G*W))^Fintype.card I * u.product R a x univ *
          price ν R n (legs q flag univ) := by
  have hx (A : Finset I) (hA : A ∈ p.2.parts) :
      ∃ t : Cumulant.Tree I, t.Fits A ∧
        |-block ν T M R x A| ≤ (fee k η a L)^A.card * branch R a x (fun _ => D) t A := by
    obtain ⟨t,ht,hb⟩ := h x A (p.2.nonempty_of_mem_parts hA) (proper hi hl hA)
    obtain ⟨i,hi',hd'⟩ := hs.far (i := t.root) (hv A hA).2.2
    have hscale := Induction.half_near hk hη (hr.1 t.root).1 (hd.half hm hi hr t.root)
    rw [abs_neg]
    exact ⟨t,ht,Induction.pay hR hk hη ha hL hd.pos (hscale.trans hd') ht (hb _ ht.1 _ hi')⟩
  obtain ⟨t,ht,hp⟩ := hp
  have h₁ := merge hν ha hR hn hd.pos hdn hw hv hl hg t hp
  let P := price ν R n (legs q flag univ)
  let Y := mark R a D * prediction (piece ν T M R K x q flag j z g p.1) n / P
  have hP : 0 < P := price_pos hν hR hn _
  have hM : 0 < mark R a D := Real.exp_pos _
  have hY : 0 ≤ Y := div_nonneg (mul_nonneg hM.le (prediction_nonneg ..)) hP.le
  have hf : 0 ≤ fee k η a L := mul_nonneg hL (Real.exp_pos _).le
  have hc := mul_nonneg hg (zero_le_one.trans hw.one)
  obtain ⟨v,hv',hb⟩ := paste (q := p) (g := g) (F := fun A => -block ν T M R x A)
    (Y := Y) (r := fun _ => D) (x := x) (R := R) (a := a) hf hc hx
    ⟨t,ht,(abs_of_nonneg hY).le.trans ((div_le_iff₀ hP).mpr h₁)⟩
  obtain ⟨u,hu,hj⟩ := Induction.join hR ha hd hv'
  refine ⟨u,hu,?_⟩
  rw [abs_mul,abs_of_nonneg hY] at hb
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left hj
    (pow_nonneg (le_max_of_le_left hf) _))
  unfold Y at h₂
  rw [← mul_div_assoc,div_le_iff₀ hP] at h₂
  apply le_of_mul_le_mul_left _ hM
  unfold P at h₂
  unfold coeff
  convert! h₂ using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
