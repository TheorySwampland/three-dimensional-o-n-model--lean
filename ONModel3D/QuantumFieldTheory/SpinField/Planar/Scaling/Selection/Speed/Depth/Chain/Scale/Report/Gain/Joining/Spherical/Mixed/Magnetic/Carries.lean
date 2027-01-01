module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Move

/-! Carry a word from its native cut into two different common
charts. The first chart retains the domain of the second, so the
same property passes through products, sums and projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Atlas (openDomain)
open QFTInfra.Foundation (radius)
variable {κ J : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Space J} {L : Space J →ₗ[J] J}
    {n i : ℕ} {B : Spacing} {q : Sphere}

def Carries (z w : Atlas.Space) (x y : Space J) :=
  x ∈ allowed J z w ∧ lift J z w x = y

namespace Carries

theorem prod {ι : Type} {s : Finset ι} {a b : ι → Space J}
    (h : ∀ i ∈ s, Carries z w (a i) (b i)) :
    Carries z w (∏ i ∈ s, a i) (∏ i ∈ s, b i) :=
  ⟨allow_prod fun i hi => (h i hi).1,by rw [map_prod]; exact prod_congr rfl fun i hi => (h i hi).2⟩

theorem sum {ι : Type} {s : Finset ι} {a b : ι → Space J}
    (h : ∀ i ∈ s, Carries z w (a i) (b i)) :
    Carries z w (∑ i ∈ s, a i) (∑ i ∈ s, b i) :=
  ⟨Submodule.sum_mem _ fun i hi => (h i hi).1,
    by rw [map_sum]; exact sum_congr rfl fun i hi => (h i hi).2⟩

theorem smul (h : Carries z w x y) (c : J) : Carries z w (c • x) (c • y) :=
  ⟨Submodule.smul_mem _ _ h.1,by rw [map_smul,h.2]⟩

theorem leg {t : Leg} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (h : t.1 ∈ openDomain u z) (h' : t.1 ∈ openDomain u w) :
    Carries z w (token J (Mixed.leg u z t)) (token J (Mixed.leg u w t)) := by
  refine ⟨?_,by rw [lift_token,transfer_leg hu hz h]⟩
  have he : (Mixed.leg u z t).1 ∈ openDomain z w := by
    change Atlas.chart z (Atlas.change u z t.1) ≠ -w
    rw [Atlas.chart_change hu hz h]
    exact h'
  let v := Mixed.leg u z t
  have hv : Valid z w (leaf ((v.1,v.2.1),v.2.2)) := fun _ => he
  have hm := hv.word (J := J)
  change (∏ _ : Fin 1, token J v) ∈ _ at hm
  rwa [Fin.prod_univ_one] at hm

theorem placed {v : Family} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (h : Valid u z v) (h' : Valid u w v) :
    Carries z w (lift J u z (word J v)) (lift J u w (word J v)) := by
  rw [word,map_prod,map_prod]
  refine prod fun i _ => ?_
  rw [lift_token,lift_token]
  have he : (v.2 i).pin.1 = (v.2 i).center := by cases v.2 i <;> rfl
  exact leg hu hz (he.symm ▸ h i) (he.symm ▸ h' i)

variable [Algebra ℝ J] (b : Book κ)

theorem front (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (hb : 1 ≤ B.val)
    (h : usable u z q B n) (h' : usable u w q B n)
    (hi : i ≤ n) (k : κ) :
    Carries z w (lift J u z (b.front J (Book.sphere B q i) k))
      (lift J u w (b.front J (Book.sphere B q i) k)) := by
  rw [Book.front,map_sum,map_sum]
  refine sum fun t _ => ?_
  rw [map_smul,map_smul]
  have hs : Mixed.Terminal.Short (Pattern.direct t.val) :=
    fun j => (t.val.property j).2.le.trans_lt (b.small.trans_lt (by norm_num))
  exact (placed hu hz (valid_pattern b hs h hb hi) (valid_pattern b hs h' hb hi)).smul _

theorem rear (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (hb : 1 ≤ B.val)
    (h : usable u z q B n) (h' : usable u w q B n)
    (hi : i ≤ n) (k : κ) :
    Carries z w (lift J u z (b.rear J (Book.sphere B q i) k))
      (lift J u w (b.rear J (Book.sphere B q i) k)) := by
  rw [Book.rear,map_sum,map_sum]
  refine sum fun t _ => ?_
  rw [map_smul,map_smul]
  have hs : Mixed.Terminal.Short (Pattern.inverted t.val) :=
    fun j => (Pattern.inverted_high t.val j).2
  exact (placed hu hz (valid_pattern b hs h hb hi) (valid_pattern b hs h' hb hi)).smul _

end Carries

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
