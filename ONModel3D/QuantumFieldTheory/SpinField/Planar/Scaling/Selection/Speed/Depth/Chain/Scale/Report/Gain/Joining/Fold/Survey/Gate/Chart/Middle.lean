module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Dossier

/-! The annular comparison at one query is invariant under changing the enclosing chart. The two descriptions involve the same private atoms and raw spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue Sensor Spot)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

theorem middle_iff (u : MeshScale m) (ℓ N R d : ℕ) (x y : L.Index) :
    y ∈ Scene.middle L ℓ N R d x ↔
      y ∈ forest L x R ∧ L.level y + d = L.level x ∧
      (R:ℝ)*u.side (L.level x)/3 ≤ dist (u.center L x) (u.center L y) ∧
      dist (u.center L x) (u.center L y) ≤ 2*((R:ℝ)*u.side (L.level x))/3 := by
  rw [Scene.middle,mem_filter,u.distance ℓ N,← u.ratio ℓ N (L.level x)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · rw [mul_left_comm (R:ℝ),mul_div_assoc (u.side N),mul_le_mul_iff_right₀ (u.positive _)]
  rw [mul_left_comm (R:ℝ),mul_left_comm (2:ℝ) (u.side N),mul_div_assoc (u.side N),
    mul_le_mul_iff_right₀ (u.positive _)]

theorem middle_eq (u : MeshScale m) (ℓ N M R d : ℕ) (x : L.Index) :
    Scene.middle L ℓ N R d x = Scene.middle L ℓ M R d x := by
  ext y
  exact (middle_iff u ℓ N R d x y).trans (middle_iff u ℓ M R d x y).symm

theorem dossier_eq (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (G : Scene L ℓ M w R z σ) (d : ℕ) (r : Issue L n → Prop)
    (he : s.val = S.val) : g.dossier d r s = G.dossier d r S := by
  rcases s with ⟨e,hs⟩
  rcases S with ⟨f,hS⟩
  change e = f at he
  subst f
  unfold Scene.dossier
  congr 1
  exact middle_eq u ℓ N M R d _

theorem transfer_query (hm : 0 < m) (u : MeshScale m) (s : Query L n ℓ N v R o)
    (hN : N ≤ M) (h : dist (u.side M • z) (u.center L (source s.val)) ≤ w*u.side M) :
    allowed L ℓ M w R z (source s.val) := by
  have hM := s.property.1.trans hN
  refine ⟨hM,?_⟩
  rw [u.offset ℓ M,mul_comm (w:ℝ)] at h
  refine ((mul_le_mul_iff_right₀ (u.positive _)).mp h).trans ?_
  have ht : size m ℓ M (L.level (source s.val)) ≤ 1 :=
    ((size_strict hm).monotone hM).trans_eq (size_self ..)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (sub_nonneg.mpr ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
