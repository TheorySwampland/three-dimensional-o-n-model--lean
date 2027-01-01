module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint

/-! Allow coefficients to vary while following a magnetic word. The limiting word has a finite prediction bound at the same outer wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian Filter Network
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Equator.Rigid (axialUnit)
open Mobius (Table)
open Mobius.Table (Mesh Converges Priced monic clean_monic sample sample_bounded sample_smul
  tracks_cell)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {x : Config 2 n} {R M : ℝ} {m : Mesh ν S p Q R}
    {hν : IsFreeBoundaryState betaChi ν} {T : Table} {Z : ℕ → Table}

def rounded (m : Mesh ν S p Q R) : Mesh ν S p Q R :=
  {m with site := fun k => Collision.cell (m.spacing k), tracks := tracks_cell m.vanishing _}

theorem read_word (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q R)
    (l : Fin n → Fin 2) (x : Config 2 n) (k : ℕ) :
    m.read hν (monic l x) k = spinWord (axialUnit hν) (m.spacing k) l (m.site k ∘ x) := by
  funext σ
  rw [Mesh.read,sample,monic,map_prod]
  exact Finset.prod_congr rfl fun i _ => MvPolynomial.eval_X _

private theorem scale_error {X Y : ℕ → Observable} {c₀ : ℝ} {c : ℕ → ℝ} {d : ℕ → ℕ}
    (hx : ∀ k, IsBoundedObservable (X k)) (hy : ∀ k, IsBoundedObservable (Y k))
    (hb : ∀ᶠ k in atTop, prediction (X k) (d k) ≤ M)
    (hc : Tendsto c atTop (𝓝 c₀))
    (he : Tendsto (fun k => prediction (X k - Y k) (d k)) atTop (𝓝 0)) :
    Tendsto (fun k => prediction (c₀ • X k - c k • Y k) (d k)) atTop (𝓝 0) := by
  have ht := (((hc.const_sub c₀).abs).mul_const M).add (hc.abs.mul he)
  rw [sub_self,abs_zero,zero_mul,mul_zero,add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => prediction_nonneg ..) ?_ ht
  filter_upwards [hb] with k hk
  have h : c₀ • X k - c k • Y k = (c₀ - c k) • X k + c k • (X k - Y k) := by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]
  rw [h]
  refine (prediction_add_le ((hx k).smul _) (((hx k).sub (hy k)).smul _) _).trans ?_
  rw [prediction_smul,prediction_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) le_rfl

theorem term (hS : IsRawField S) (hp : p ≠ 0) (hR : 0 < R) (l : Fin n → Fin 2)
    {c₀ : ℝ} {c : ℕ → ℝ} {v : ℕ → Config 2 n}
    (hx : Function.Injective x) (hi : ∀ i, x i ∈ Metric.ball (0 : Point 2) R)
    (hc : Tendsto c atTop (𝓝 c₀)) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun k => prediction (m.read hν (c₀ • monic l x) k -
      (rounded m).read hν (c k • monic l (v k)) k) (m.radius k)) atTop (𝓝 0) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,m.vanishing,m.law⟩
  obtain ⟨B,hB⟩ := Table.priced hν hS hp hQ hR (clean_monic l hx hi)
  have h := interior_word (m := m) hν hS hp hR l hx
    (fun i => mem_ball_zero_iff.mp (hi i))
    (z := fun k => m.site k ∘ x) (y := fun k => (rounded m).site k ∘ v k)
    (fun i => m.tracks (x i) (Set.mem_univ _))
    (tendsto_pi_nhds.mp (Equator.Magnetic.rounded_limit m.vanishing hv))
  have he : Tendsto (fun k => prediction (m.read hν (monic l x) k -
      (rounded m).read hν (monic l (v k)) k) (m.radius k)) atTop (𝓝 0) := by
    simp only [read_word]
    exact h
  have ht := scale_error (fun k => sample_bounded _ _ _) (fun k => sample_bounded _ _ _)
    (hB m 1 one_pos) hc he
  simpa only [Mesh.read,sample_smul] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
