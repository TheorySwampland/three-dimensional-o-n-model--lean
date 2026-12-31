module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Piece
import Mathlib.Tactic.Linarith

/-! Sweep a raised graph across the whole aperture. The external
observer is fixed during the sweep. Restriction to a local frame
takes place after splitting the charge into increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Loop.Time Biarc
open Strong.Opening (frameCharge separate_frame)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {M : Set ℂ → VonNeumannAlgebra H} {c a s w : ℝ} {n : ℕ} {u : ℝ≥0∞}
    {D : ℕ → Set ℂ} {A B F J : Set ℂ}

local notation "𝓜" => planeNet G.net

def Increment (x : H) (M : Set ℂ → VonNeumannAlgebra H) (J A B : Set ℂ)
    (u : ℝ≥0∞) : Prop :=
  ∃ F ⊆ J, IsOpen F ∧ Seam M (frontier F) ∧ (B ∩ J) \ closure A ⊆ F ∧
    frameCharge x M A F ((B ∩ J) \ closure A) ≤ u

theorem Increment.charge (h : Increment x 𝓜 J A B u)
    (m : Seamless 𝓜) (v : Vacuum x) (ha : IsOpen A) (hb : IsOpen B) (hj : IsOpen J)
    (hs : Seam 𝓜 (frontier A)) (hr : Seam 𝓜 (frontier J))
    (hm : Bornology.IsBounded J) (hi : A ∩ J ⊆ B) :
    chargeAt x (𝓜 (A ∩ J)) (𝓜 (B ∩ J)) (𝓜 J).commutant ≤ u := by
  obtain ⟨F,hf,ho,he,hy,hc⟩ := h
  have hz : Apart (𝓜 (B ∩ J)) (𝓜 J).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone inter_subset_right
  have hw : (B ∩ J) \ closure (A ∩ J) = (B ∩ J) \ closure A := by
    refine Subset.antisymm ?_ (fun _ h => ⟨h.1,fun ht => h.2 (closure_mono inter_subset_left ht)⟩)
    intro z hz
    refine ⟨hz.1,fun h => hz.2 (_root_.mem_closure_iff.mpr ?_)⟩
    intro U hU hu
    obtain ⟨y,⟨hy,hj'⟩,ha'⟩ := _root_.mem_closure_iff.mp h (U ∩ J) (hU.inter hj) ⟨hu,hz.1.2⟩
    exact ⟨y,hy,ha',hj'⟩
  have hh : (A ∩ J) ∩ F = A ∩ F := by rw [inter_assoc,inter_eq_self_of_subset_right hf]
  have ht := Pivot.frame_control m v (ha.inter hj) (hb.inter hj) ho
    (subset_inter hi inter_subset_right) (rim_inter m hs hr) he hz (anti (m.planar.isotone hf))
    (hm.subset hf) (hw.subset.trans hy)
  rw [frameCharge,hw,hh] at ht
  exact ht.trans hc

theorem chain [TopologicalSpace.SeparableSpace H]
    (q : Lower.Source G τ V) (v : Vacuum x) (hr : Corner.Rotations G ξ)
    (hc : Corner.Circles G) (ha : 0 < a) (hs : 0 < s)
    (ho : ∀ i, IsOpen (D i)) (he : ∀ i, Seam 𝓜 (frontier (D i)))
    (hi : ∀ i < n, D i ∩ room c a s ⊆ D (i+1))
    (h₀ : D 0 ∩ room c a s = {z : ℂ | z.im < 0} ∩ room c a s)
    (hn : D 0 ∩ room c a s ⊆ D n)
    (hy : box c (a+s/3) 0 w ⊆ D n ∩ room c a s)
    (h : ∀ i < n, Increment x 𝓜 (room c a s) (D i) (D (i+1)) u) :
    fee x 𝓜 c a s w ≤ (n:ℝ≥0∞)*u := by
  let J := room c a s
  let A := {z : ℂ | z.im < 0}
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hj := opened c a s
  have hm := bounded c a s
  have hr' : Seam 𝓜 (frontier J) := rim m hr _ _ _ _
  have hz : Apart (𝓜 (D n ∩ J)) (𝓜 J).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact q.planar.isotone inter_subset_right
  have hl : D 0 ∩ J ⊆ box c (a+s) (-s) 0 := by
    rw [show D 0 ∩ J = A ∩ J from h₀]
    exact fun _ h => ⟨by linarith only [h.2.1,hs],by linarith only [h.2.2.1,hs],h.1⟩
  have hA : IsOpen A := isOpen_lt Complex.continuous_im continuous_const
  have hp := (push c a hs).outer q hA hm (box_open _ _ _ _) (top_occupied c ha hs)
  have hq : (𝓜 (box c (a+s) 0 s)).commutant ≤ join (𝓜 (D 0 ∩ J)) (𝓜 J).commutant := by
    rw [show D 0 ∩ J = A ∩ J from h₀]
    have hh := join_le.mpr ⟨separate_frame m hA hj hr',le_join_right _ _⟩
    have hu := anti ((anti hh).trans hp)
    rwa [VonNeumannAlgebra.commutant_commutant] at hu
  have ht : Tip.Covers (𝓜 (box c (a+s) (-s) 0)) (𝓜 (box c (a+s) 0 s)).commutant
      (𝓜 (box c (a+s/3) 0 w)) (𝓜 (D 0 ∩ J)) (𝓜 (D n ∩ J)) (𝓜 J).commutant :=
    ⟨exterior_matrix m hc q.unit hj hm (occupied c ha hs),hz,𝓜 (D 0 ∩ J),le_rfl,
      q.planar.isotone hl,hq,join_le.mpr ⟨q.planar.isotone (subset_inter hn inter_subset_right),
        q.planar.isotone hy⟩⟩
  refine (ht.bound v (q.planar.locality (disjoint_left.mpr fun _ hx hy =>
    (lt_asymm hx.2.2 hy.2.1)))).trans ?_
  refine (Tip.partition (P := fun i => 𝓜 (D i ∩ J)) (n := n) v hz
    (fun i hi' => q.planar.isotone (subset_inter (hi i hi') inter_subset_right))).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.range n) fun i hi' =>
    (h i (Finset.mem_range.mp hi')).charge m v (ho i) (ho _) hj (he i) hr' hm
      (hi i (Finset.mem_range.mp hi'))
  rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
