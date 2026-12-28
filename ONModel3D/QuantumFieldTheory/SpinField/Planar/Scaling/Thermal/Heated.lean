module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Local

/-! Local dipole response at a fixed positive dose, along a sequence
of vanishing scaled mass. All signed windows, shrinking configurations
and heat tests are taken on the same realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Critical Heat Filter NonGaussian
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e η κ : ℝ}

theorem Measured.dipoles (hm : Measured h E κ) (he : Insertion h E)
    (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) (hκ : Δ ≤ κ)
    (hw : ∀ N : ℕ, ∃ M, Direction.Tests E N M) (hex : Heated.Expansion P Δ) :
    DipoleTests h hν hS hp (hb.tendsto_T hν hp) ht hg.relative κ := by
  have hκ' := hΔ.le.trans hκ
  have hy := (hm.trials he hf hν hS hp hb hd ht hz hg.relative).terminal
  have hsep := hy.separated (hg := hg) hΔ hκ' hex
  have hshort := hex.short hg.relative hΔ.le hΔ' hκ'
  intro N δ hδ
  obtain ⟨M,hM⟩ := hw N
  obtain ⟨j,a,ha,htest⟩ := hsep N δ hδ
  obtain ⟨α,K,hα,hK,hu⟩ := hshort.uniform hκ' hκ N ha
  have hl := hM.localWindow he hf hν hS hp hb hd ht hz hg.relative
  refine ⟨j,_,M+2,α,depth N,K,hl,hα,hK,?_⟩
  filter_upwards [hu,htest,eventually_far N] with s hs ht' hs'
  refine ⟨_,_,_,_,hs.1,hs.2.1,fun x hx => ?_⟩
  obtain ⟨z,hz',hw'⟩ := ht' hs' x.val (hs.2.2 x) hx
  exact ⟨_,⟨x.val.sensor he hs' z hz',⟨hs',x.val,z,hz',rfl⟩,rfl⟩,hw'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
