module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Tactic.Linarith

/-! Close the same prediction price under convergence of clean polynomials. Select one witness mesh for the limiting table and approximate on its own subsequence. -/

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

theorem read_sum (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q R)
    {J : Type} (s : Finset J) (T : J → Table) (k : ℕ) :
    m.read hν (∑ j ∈ s, T j) k = ∑ j ∈ s, m.read hν (T j) k := by
  funext σ
  rw [Mesh.read,sample,map_sum,Finset.sum_apply]
  rfl

theorem continuity (hS : IsRawField S) (hp : p ≠ 0) (hR : 0 < R)
    (h : Converges atTop Z T (Metric.ball 0 R)) :
    Tendsto (fun k => prediction (m.read hν T k - (rounded m).read hν (Z k) k) (m.radius k))
      atTop (𝓝 0) := by
  obtain ⟨J,_,n,i,c,c₀,v,x,hZ,hT,hc,hv,hx,hi⟩ := h
  have ht := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
    term (m := m) (hν := hν) hS hp hR (i j) (hx j) (hi j) (hc j) (hv j)
  rw [Finset.sum_const_zero] at ht
  refine squeeze_zero (fun _ => prediction_nonneg ..) (fun k => ?_) ht
  rw [hT,hZ,read_sum,read_sum,← Finset.sum_sub_distrib]
  exact Stress.Fixed.Gap.Screen.Flow.prediction_sum (fun j _ =>
    (sample_bounded _ _ _).sub (sample_bounded _ _ _)) _

theorem closed_price (hS : IsRawField S) (hp : p ≠ 0) (hR : 0 < R)
    (h : Converges atTop Z T (Metric.ball 0 R))
    (hb : ∀ᶠ n in atTop, Priced hν S p Q (Z n) R M) :
    Priced hν S p Q T R M := by
  intro m ε hε
  by_contra hn
  have hbad : ∃ᶠ k in atTop, M + ε < prediction (m.read hν T k) (m.radius k) := by
    simpa only [not_eventually,not_le] using hn
  have hsel (n : ℕ) : ∃ k ≥ n, M + ε < prediction (m.read hν T k) (m.radius k) ∧
      (Priced hν S p Q (Z n) R M →
        prediction ((rounded m).read hν (Z n) k) (m.radius k) ≤ M + ε/2) := by
    have hc : ∀ᶠ k in atTop, Priced hν S p Q (Z n) R M →
        prediction ((rounded m).read hν (Z n) k) (m.radius k) ≤ M + ε/2 := by
      by_cases hz : Priced hν S p Q (Z n) R M
      · exact (hz (rounded m) (ε/2) (half_pos hε)).mono fun _ hk _ => hk
      exact .of_forall fun _ hz' => (hz hz').elim
    obtain ⟨k,hk,hk',hk''⟩ := (hbad.and_eventually ((eventually_ge_atTop n).and hc)).exists
    exact ⟨k,hk',hk,hk''⟩
  choose k hk hf hg using hsel
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have ht := continuity (hν := hν) (m := m.sub hk') hS hp hR h
  obtain ⟨n,hn,he⟩ := (hb.and (ht.eventually_le_const (half_pos hε))).exists
  have he' : prediction (m.read hν T (k n) - (rounded m).read hν (Z n) (k n)) (m.radius (k n)) ≤
      ε/2 := he
  have ho : IsBoundedObservable (m.read hν T (k n)) := sample_bounded _ _ _
  have hw : IsBoundedObservable ((rounded m).read hν (Z n) (k n)) := sample_bounded _ _ _
  have hh := (prediction_add_le (ho.sub hw) hw _).trans (add_le_add he' (hg n hn))
  rw [sub_add_cancel] at hh
  exact (hf n).not_ge (hh.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
