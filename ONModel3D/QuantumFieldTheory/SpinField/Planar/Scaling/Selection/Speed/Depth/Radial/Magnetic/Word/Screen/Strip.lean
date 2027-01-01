module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Project

/-! Deleting any nonempty collection of strips pays one separation on the reduced experiment of any omitted strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset PowerSeries WordJet
open WordJet.Shield (mix defect estimate)
open WordJet.Refine (project mean)
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Ω Ξ B U V : Type} [Fintype Ω] [Fintype Ξ]
    {q : Ω → ℝ} {r : Ξ → ℝ} {f : Ω → Ξ} {b : Ω → B} {u : Ω → U} {v : Ω → V}
    {F : Ω → Direction} {k : ℕ} {K T δ : ℝ}

open WordJet.Shield (batch retain weight retain_eq density tilt Potentials cost)
variable {A I : Type} {S : Finset I} {D : Finset A}
    {P : A → Ω → Direction} {tag : A → Option I}

theorem separate (hq : ∀ x ∈ univ, 0 ≤ q x) (hk : k < S.card)
    {L : I → Ω → Direction} {G : Ω → Direction}
    (hf : ∀ i ∈ S, ∀ x ∈ univ, constantCoeff (L i x) = 1)
    (ht : 0 < T) (hK : 0 ≤ K) (hd : 0 ≤ δ)
    (hc : ∀ J ⊆ S, J.Nonempty → Reduced q b u v (Shield.weight S L G J) δ)
    (hm : ∀ J ⊆ S, J.Nonempty → ∑ x, q x * testNorm k 1 (Shield.weight S L G J x)^4 ≤ K) :
    ∑ x, q x * |coeff k (defect b u v univ q (Shield.weight S L G ∅) x)| ≤
      (2:ℝ)^S.card * (T * δ + 8 * K / T) := by
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (Shield.delete_bound hk hf q b u v x G) (hq x hx)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hu (J : Finset I) (hJ : J ∈ S.powerset.erase ∅) :
      ∑ x, q x * |coeff k (defect b u v univ q (Shield.weight S L G J) x)| ≤ T*δ+8*K/T := by
    obtain ⟨hne,hs⟩ := mem_erase.mp hJ
    have hn := ne_empty_iff_nonempty.mp hne
    have hj := mem_powerset.mp hs
    exact (hc J hj hn).bound ht (hm J hj hn)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [card_powerset,Nat.cast_pow,Nat.cast_ofNat] using
    Nat.cast_le (α := ℝ) |>.mpr (show (S.powerset.erase ∅).card ≤ S.powerset.card from card_erase_le)

def Strips (q : Ω → ℝ) (b : Ω → B) (u : Ω → U) (v : Ω → V)
    (S : Finset I) (D : Finset A) (tag : A → Option I) (P : A → Ω → Direction) (δ : ℝ) :=
  (∀ a ∈ D, tag a ∈ S.insertNone) ∧
    ∀ J ⊆ S, J.Nonempty → Reduced q b u v (retain S D tag (fun a x => tilt (P a x)) J) δ

theorem Strips.bound (h : Strips q b u v S D tag P δ)
    (hp : Potentials univ q D P k K) (hk : k < S.card) (ht : 0 < T) (hd : 0 ≤ δ) :
    ∑ x, q x * |coeff k (defect b u v univ q (density D P) x)| ≤
      (2:ℝ)^S.card * (T * δ + 8 * Shield.cost D.card k K / T) := by
  let L := fun i x => tilt (P i x)
  have he : retain S D tag L ∅ = fun x => ∏ a ∈ D, L a x := by
    rw [retain_eq,sdiff_empty,filter_true_of_mem h.1]
  rw [Shield.defect_congr (fun x hx => hp.factor hx),← he]
  have hK := Shield.cost_one D.card k hp.one
  refine separate (L := fun i => batch D tag L (some i)) (G := batch D tag L none)
    hp.nonneg hk ?_ ht (zero_le_one.trans hK) hd h.2 ?_
  · intro i _ x hx
    rw [batch,map_prod]
    exact prod_eq_one fun a ha => Shield.tilt_unit (hp.zero a (mem_filter.mp ha).1 x hx)
  intro J _ _
  change ∑ x, q x * testNorm k 1 (retain S D tag L J x)^4 ≤ _
  rw [retain_eq]
  refine (Shield.product_moment (k := k) (p := 4) (F := L) hp.nonneg hp.mass_bound
    (fun a ha x hx => Shield.tilt_unit (hp.zero a (mem_filter.mp ha).1 x hx))
    (fun a ha => Shield.tilt_moment hp.nonneg
      (hp.zero a (mem_filter.mp ha).1) (hp.moment a (mem_filter.mp ha).1))).trans ?_
  have hx := hp.one
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.cast_le.mpr (card_filter_le _ _)) le_rfl) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
