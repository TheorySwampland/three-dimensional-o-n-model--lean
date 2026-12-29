module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Density

/-! # Simultaneously refresh the labels of a full XY panel

One independent white table supplies all the selected labels at once.
Finite cylinder probabilities determine the law of the resulting
infinite table including labels at all the other precisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Equator.Window.Ramp Equator.Window.Ramp.Dual

def spins (B : Finset Site) : Refresh White.same White.base (truth B) (Pattern 2 B) where
  ρ := ⟨reference 2 B,inferInstance⟩
  put := White.fill B
  fresh := White.refresh_fill B
  fixed := by
    rintro x z (j|j) hj
    · have hh : j ∉ B := fun he => hj (mem_image_of_mem Sum.inl he)
      simp [White.same,White.fill,fillRegion,hh]
    · rfl
  matchAt := by
    rintro x y z (j|j) hj
    · by_cases he : j ∈ B
      · simp [White.same,White.fill,fillRegion,he]
      · have hn : (Sum.inl j : Label) ∉ truth B := by simp [truth,he]
        simpa only [White.same,White.fill,fillRegion,dite_eq_right he] using
          hj.resolve_left hn
    · exact hj.resolve_left (by simp [truth])

namespace Fresh

def renew (D : Finset White.Tag) (p : (White.Tag → Channel.Vector) × (White.Tag → Channel.Vector))
    (j : White.Tag) : Channel.Vector :=
  if j ∈ D then p.2 j else p.1 j

theorem renew_fresh (D : Finset White.Tag) :
    MeasurePreserving (renew D) (White.noise.prod White.noise) White.noise := by
  have hf : Measurable (renew D) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ D
    · simp only [renew,ite_eq_left hi]
      exact (measurable_pi_apply _).comp measurable_snd
    simp only [renew,ite_eq_right hi]
    exact (measurable_pi_apply _).comp measurable_fst
  refine ⟨hf,?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  have he : renew D ⁻¹' Set.pi (s : Set White.Tag) t =
      Set.pi (↑(s \ D) : Set White.Tag) t ×ˢ Set.pi (↑(s ∩ D) : Set White.Tag) t := by
    ext p
    rw [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_pi, Set.mem_pi]
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro j hj
        obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
        simpa only [renew,ite_eq_right hn] using h j hs
      · intro j hj
        obtain ⟨hs,hn⟩ := mem_inter.mp hj
        simpa only [renew,ite_eq_left hn] using h j hs
    · rintro ⟨ha,hb⟩ j hj
      by_cases hn : j ∈ D
      · simpa only [renew,ite_eq_left hn] using hb j (mem_inter.mpr ⟨hj,hn⟩)
      · simpa only [renew,ite_eq_right hn] using ha j (mem_sdiff.mpr ⟨hj,hn⟩)
  rw [Measure.map_apply hf (.pi s.countable_toSet fun j _ => ht j), he, Measure.prod_prod,
    White.noise, Measure.infinitePi_pi _ (fun j _ => ht j),
    Measure.infinitePi_pi _ (fun j _ => ht j),
    ← prod_union (disjoint_sdiff_inter s D),sdiff_union_inter]

end Fresh

/-- Simultaneous replacement by the corresponding entries of one
independent table preserves the entire free product. -/
def group (D : Finset White.Tag) :
    Refresh White.same White.base (D.image Sum.inr) (White.Tag → Channel.Vector) where
  ρ := ⟨White.noise,inferInstance⟩
  put := fun p => (p.1.1,Fresh.renew D (p.1.2,p.2))
  fresh := ((MeasurePreserving.id White.spins).prod (Fresh.renew_fresh D)).comp
    (measurePreserving_prodAssoc White.spins White.noise White.noise)
  fixed := by
    rintro x z (j|j) hj
    · rfl
    · exact ite_eq_right (fun h => hj (mem_image_of_mem Sum.inr h))
  matchAt := by
    rintro x y z (j|j) hj
    · exact hj.resolve_left (by simp)
    · by_cases he : j ∈ D
      · simp [White.same,Fresh.renew,he]
      simp only [White.same,Fresh.renew,ite_eq_right he]
      exact hj.resolve_left (by simpa)

/-- A panel refreshes the actual Gaussian label at the advertised
precision, independently of all the exact spins. -/
def panel (B : Equator.Window.Ramp.Panel) :
    Refresh White.same White.base B.read (White.Tag → Channel.Vector) := by
  have he : B.read = (B.support.image fun i => (i,B.weight i)).image Sum.inr := by
    rw [Equator.Window.Ramp.Panel.read,Finset.image_image]
    rfl
  rw [he]
  exact group _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
end
