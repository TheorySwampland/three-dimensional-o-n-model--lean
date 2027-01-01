module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Index

/-! Expand the full private update by Fourier modes, keeping the
inactive sites in the product. At unit total each inactive input
reduces to the empty graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Report (Step Active Mode vacuum)
open Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
    (S : Step F u Δ σ m A Θ) (K : Reference.Channel (width m) A)
    (Y : A → Mass F u) (c : A)

def probability (K : Reference.Channel (width m) A) {r : ℝ} (c : A) (a : Child m r → A) :=
  (K.rule (fun i => fill c a i.val)).mass c

def layout (S : Step F u Δ σ m A Θ) : Placement.Layout F u u (Report.zone m S.r).card := Initial.Step.layout S (row m S.r)

def productMap (S : Step F u Δ σ m A Θ) :=
  (layout S).product S.η S.protect S.region.small

def update : Mass F u :=
  ∑ a : Child m S.r → A, probability K c a • productMap S (fun i => Y (a i))

variable (s : Active m S.r) (j : Fin s.val.card → Mode A)

def bundle (i : Child m S.r) := ∑ a, weight s S.mark j i a • Y a

theorem bundle_index (i : Fin s.val.card) :
    bundle S Y s j (index s i) = Initial.Step.raw S.mark Y (j i) := by
  simp only [bundle,weight_index,Initial.Step.raw]

theorem bundle_empty (hY : ∑ a, Y a = vacuum F u S.η)
    {i : Child m S.r} (hi : ¬∃ l, index s l = i) :
    bundle S Y s j i = vacuum F u S.η := by
  simp only [bundle,weight,Function.extend_apply' _ _ _ hi,Pi.one_apply,one_smul,hY]

theorem product_bundle :
    productMap S (bundle S Y s j) =
      ∑ a : Child m S.r → A, Report.observable S.mark (fill c a) s.val j •
        productMap S (fun i => Y (a i)) := by
  unfold bundle
  rw [ContinuousMultilinearMap.map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [(productMap S).map_smul_univ (fun i => weight s S.mark j i (a i)) (fun i => Y (a i)),
    product s S.mark j c a]

theorem expansion (hk : S.weights.Realizes K S.mark S.r) :
    update S K Y c = ∑ θ, ∑ s : Active m S.r, ∑ j, S.weights.coefficient c θ s.val j •
      productMap S (bundle S Y s j) := by
  simp only [update,probability,hk.identity,sum_smul,mul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [product_bundle S Y c,smul_sum]

theorem analytic : AnalyticAt ℝ (update S K) Y := by
  refine AnalyticAt.pi (f := fun c z => update S K z c) fun a => ?_
  unfold update
  exact Finset.analyticAt_fun_sum _ fun z _ => (analyticAt_const (v := probability K a z)).smul
    ((productMap S).analyticAt.comp (AnalyticAt.pi (f := fun i (x : A → Mass F u) => x (z i)) fun i =>
      (ContinuousLinearMap.proj (z i) : (A → Mass F u) →L[ℝ] Mass F u).analyticAt Y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
