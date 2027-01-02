module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Price

/-! Move the two private tests up to a selected deletion. The public record and the translated embedding still use the original ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip

open Critical Reference Finset WordJet
open Recovery.Layer.Band.Tree (combine extent power)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Magnetic.Word.Survey (Sheet ring position)
open Magnetic.Word.Cross (Place)
open Magnetic.Word.Random (Kernel Paid)
open Magnetic.Word.Latent (side noisy shell triple outcome stage)
open Magnetic.Word.Screen (Band Half)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m t H N D k : ℕ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {u : Site} {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    (hS : S ⊆ box (2*D)) (P : Place D H N (extent m t)) (hH : H ≤ N)
    (b : Law A)

local notation "R" => power (Meet.Terminal.rule hc) t
local notation "E" => Equiv.trans (Ring.divide A (Nat.div_le_self H 2))
  (Equiv.prodCongr (Equiv.refl _) (Equiv.symm (position (A := A) u H)))

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
local notation "C" => Ring.hide b (H/2) R
local notation "Q" => Cross.actual C q.toMeasure hH
local notation "Y" => noisy (Cross.auxiliary b H) (shell a)

variable (F : Kernel (↥S → A) I) (G : Kernel (↥S → A) J) (L : Strip H) {δ : ℝ}
local notation "U₀" => side hS P F
local notation "V₀" => side hS P G
local notation "W₀" => Kernel.law (Kernel.pair U₀ V₀) Q
local notation "D₀" => triple Y (F.along Prod.fst) (G.along Prod.fst)
local notation "D₁" => triple (shell a) (F.along Prod.fst) (G.along Prod.fst)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem visible (hz : P.z = width (extent m t) • u)
    (h : L.Sides m t u F.mass G.mass) (i : Fin (k+1)) :
    Cross.Inner (L.band.low i) (U₀).mass ∧ Cross.Outer (L.band.high i) (V₀).mass := by
  have he : center 0 (extent m t) u = P.z := by simp only [center,zero_add,hz]
  constructor
  · intro x y hxy
    refine h.inside _ _ fun v hv => ?_
    rw [he] at hv
    exact hxy ⟨v.val-P.z,P.covers v.val (Critical.Cut.box_subset
      (by omega : 2*D ≤ 4*D) (hS v.property))⟩
      (Critical.Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right _ (L.low i)) _) hv)
  intro x y _ hxy
  refine h.outside _ _ fun v hv => ?_
  rw [he] at hv
  exact hxy ⟨v.val-P.z,P.covers v.val (Critical.Cut.box_subset
    (by omega : 2*D ≤ 4*D) (hS v.property))⟩ (fun ht =>
      hv (Critical.Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right _ (L.high i)) _) ht))

theorem deleted (hz : P.z = width (extent m t) • u)
    (h : L.Sides m t u F.mass G.mass) (i : Fin (k+1))
    (hh : Paid C q hH (L.band.low i) (L.inside i) δ) :
    ∃ (Ψ : Type) (_ : Fintype Ψ),
      Nonempty (Half W₀ (P.view ∘ Prod.fst) (fun x => E x.1.1)
        (fun x => x.2.1) (fun x => x.2.2) P.z (extent m t) L.band i δ Ψ) := by
  obtain ⟨hi,ho⟩ := visible hS P F G L hz h i
  exact Random.ready (L.contains i) (L.inside i) hH P E hi ho hh rfl rfl

include hS in
set_option maxHeartbeats 1000000 in
theorem measure (hq : Homogeneous q) (hz : P.z = width (extent m t) • u)
    (h : L.Sides m t u F.mass G.mass) (i : Fin (k+1))
    (hh : Paid C q hH (L.band.low i) (L.inside i) δ) :
    Shield.mix univ (outcome q D₁) Prod.fst Ring.swap δ := by
  have hj := (Latent.joint hc a hS P hH b F G hq hz).main.push
  rw [Latent.noise_outcome] at hj
  obtain ⟨hi,ho⟩ := visible hS P F G L hz h i
  refine Random.noise_mix (p := Cross.auxiliary b H) ?_
  exact Random.convert_mix (L.contains i) (L.inside i) hH
    (Cross.panel_push C q.toMeasure _ (L.inside i) hH)
    (Random.reduced_nonneg _ (L.inside i) hH) hh hi ho E hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip
end
