module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Scale

/-! Every sensed experiment on the initial exponential box is an actual sparse trace of uniformly polynomial length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Magnetic.Word.Cluster (rings)
open Filter

variable [Nonempty A]

set_option maxHeartbeats 1200000 in
theorem result (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K) (B : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ S ⊆ box (Probe.size B j),
      ∀ {I : Type} [Fintype I] (F : (↥S → A) → I → ℝ), ∀ n ≤ B*j, Sensed K (j^B) n F →
        ∃ t ≤ j^C, ∃ Q : Kernel (↥S → A) I, Q.mass = F ∧ Path K C j t (-(j:ℤ)) Q := by
  obtain ⟨C,hC,hc₀⟩ := ample m B
  refine ⟨C,hC,?_⟩
  filter_upwards [hc₀] with j c S hs I hI F n hn hF
  let d := depth B j
  let L := budget B j d
  have hd : n ≤ d := hn.trans (Nat.mul_le_mul_right j (by omega))
  have h₀ := pad hF hd
  have h₁ : S ∪ rings (j^3) ∅ ⊆ box (radius L d) := by
    refine union_subset (hs.trans (Cut.box_subset ((domain B j).trans (Nat.le_add_right ..)))) ?_
    intro x hx
    obtain ⟨a,ha,_⟩ := mem_biUnion.mp hx
    exact False.elim (notMem_empty _ ha)
  have hi : (-(j:ℤ)).natAbs + d ≤ C*j := by simpa only [Int.natAbs_neg,Int.natAbs_natCast] using c.height
  have h₂ : Cluster.cost (j^3) ∅ + d*(j^B*(j^3+j^3)) ≤ L := by
    simp only [Cluster.cost,sum_empty,zero_add]
    exact le_rfl
  obtain ⟨r,hr,hp⟩ := build c hm hc le_rfl hi h₀
    (fun a ha => False.elim (notMem_empty _ ha)) h₁ h₂
  refine ⟨r+1,(Nat.add_le_add_right hr _).trans c.steps,kernel h₀,rfl,?_⟩
  exact Path.post ⟨hp.support.1,subset_union_left.trans hp.support.2⟩
    (forget (kernel h₀) _) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
