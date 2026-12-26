module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Room
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Submatrix

/-! The logarithm on the full set of slots gives the difference of the two restricted cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint


open scoped Classical
open Table.Partition (size LinearOn)
open Schatten (norm)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R k d : ℕ}
    {B : Control.Board μ s w R K J} {j : Fin K} {ξ : Record K}
    {f : ℕ → Record K → Prop} {a δ : ℝ}

variable {r : ℕ} {C : Finset (Fin r)} {U : Set ↥(slab s w R)}

def restricted (E : (Ω → ℝ) → ℝ) (Q : ↥(slab s w R) → Ω → ℝ)
    (U : Set ↥(slab s w R)) (e : Fin r) (I : Tag R) :=
  Tensor.restrict e (I.region s w)
    fun x => if ∀ i, x i ∈ U then Tensor.joint E Q x else 0

omit [MeasurableSpace Ω] in
theorem difference {E E₀ : (Ω → ℝ) → ℝ} {Q : ↥(slab s w R) → Ω → ℝ}
    (hE : LinearOn E Q) (h₁ : E (fun _ => 1) = 1) (e : Fin r) (I : Tag R) :
    size (restricted E Q U e I - restricted E₀ Q U e I) =
      size (Cap.logBlock (Cap.relative E₀ E Q (slots U e I)) univ) := by
  let b : ↥(univ : Finset (Fin r)) ≃ Fin r := Equiv.subtypeUnivEquiv mem_univ
  have hB : (univ : Finset (Fin r)).Nonempty := ⟨e,mem_univ e⟩
  have : Nonempty ↥(univ : Finset (Fin r)) := ⟨⟨e,mem_univ e⟩⟩
  rw [← Table.Partition.size_equiv (b.symm.arrowCongr (Equiv.refl ↥(slab s w R)))]
  congr 1
  funext x
  change _ = Cap.logBlock _ _ (x ∘ b)
  rw [Cap.relative_log _ _ hE h₁ hB,Table.Partition.joint_equiv,Table.Partition.joint_equiv]
  have ht : (∀ i : ↥(univ : Finset (Fin r)), slots U e I i ((x ∘ b) i)) ↔
      x e ∈ I.region s w ∧ ∀ i, x i ∈ U := by
    refine ⟨fun h => ⟨(h ⟨e,mem_univ e⟩).2 rfl,fun i => (h ⟨i,mem_univ i⟩).1⟩,
      fun h i => ⟨h.2 i,fun he => ?_⟩⟩
    change x i.val ∈ _
    rw [he]
    exact h.1
  simp only [Pi.sub_apply,restricted,Tensor.restrict,Cap.mask,ht]
  by_cases hx : x e ∈ I.region s w
  · by_cases hy : ∀ i, x i ∈ U <;> simp [hx,hy]
  simp [hx]

theorem norm_difference (h : Ratio B.T j.val k ξ) (hL : 3 < B.Λ.L) (hJ : 3 ≤ J)
    (ha : 0 ≤ a) (hb : B.inside f a δ j ξ) (hr : Room a B.Λ.v)
    (hlive : ∀ x ∈ U, count B.site x (j.val+1) < B.m)
    (hd : 2 ≤ r) (hd' : r ≤ 3) (e : Fin r) (I : Tag R) :
    norm 4 (unfold e (restricted (B.T.mean k ξ) B.Q U e I) -
      unfold e (restricted (B.T.mean j ξ) B.Q U e I)) ≤ I.width^(δ/2) / 2 := by
  have hE : LinearOn (B.T.mean k ξ) B.Q := fun _ y =>
    Table.Partition.linear_integral (fun S => (Walk.Tame.prod S
      (fun i => B.tame (y i))).integrable (B.T.density_integrable k ξ)) _
  let X := restricted (B.T.mean k ξ) B.Q U e I - restricted (B.T.mean j ξ) B.Q U e I
  change norm 4 (unfold e X) ≤ _
  exact (Schatten.norm_four_le_two _).trans ((Schatten.norm_two_unfold e X).trans_le
    ((difference hE (Walk.mean_one h.nonzero) e I).trans_le
      (small_log h hL hJ ha hb hr hlive hd hd' e I)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
