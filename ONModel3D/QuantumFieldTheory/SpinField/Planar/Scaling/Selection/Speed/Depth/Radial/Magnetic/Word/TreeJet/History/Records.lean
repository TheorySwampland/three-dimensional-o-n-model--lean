module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Parallel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Record

/-! Observe finitely many rings, possibly at different depths, when their bottom inputs are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

variable [Nonempty A]

theorem Sensed.records (K : Channel (width m) A) (T : I → ℕ) (Y : I → Finset Site)
    (ht : ∀ i, T i + 1 ≤ n) (hs : ∀ i, inputs K (Y i) (T i) ⊆ S)
    (hb : ∑ i, (Y i).card ≤ b)
    (hd : Pairwise fun i j => Disjoint (inputs K (Y i) (T i)) (inputs K (Y j) (T j))) :
    Sensed K b n (S := S) (I := ∀ i, ↥(Y i) → A)
      (fun x a => ∏ i, (rows K (Y i) (T i) (project (hs i) x)).mass (a i)) := by
  by_cases hc : K.cell.Nonempty
  · exact Sensed.parallel hc hs hd hb _ (fun i => Sensed.record K (Y i) (T i) (ht i))
  have he : K.cell = ∅ := not_nonempty_iff_eq_empty.mp hc
  have hu (i) : inputs K (Y i) (T i) ⊆ ∅ := by
    cases T i <;> intro z hz <;> simp [inputs,Channel.support,he,mem_biUnion] at hz
  let f := fun (x : ↥(∅ : Finset Site) → A) (a : ∀ i, ↥(Y i) → A) =>
    ∏ i, (rows K (Y i) (T i) (project (hu i) x)).mass (a i)
  have hf : privateLaw f := by
    refine ⟨fun x a => prod_nonneg fun i _ => (Law.positive _ _).le,fun x => ?_⟩
    unfold f
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => Law.total _
  exact Sensed.lower (empty_subset S) (by simp) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
