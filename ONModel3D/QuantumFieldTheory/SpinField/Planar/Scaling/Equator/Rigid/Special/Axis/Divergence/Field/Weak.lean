module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Moderate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Record
import Mathlib.Tactic.Ring

/-! One report table, tested by a continuous function of finitely many field
values. The signals of the table and the field values are recorded on one
sample, and the limit is taken on their joint law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Key Data Motion Stage Tame Path)
open Report (restrict measurable_restrict root_restrict controlled_restrict)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology OnePoint

variable {ν : Grid.Law} {μ : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {e : ℕ → Spacing} {ℓ : ℕ → ℝ} {a : Spacing} {c M : ℝ}
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {L : Type} [Fintype L] (col : L → Fin 2) (g : L → RealTest)

/-- The joint tests: the channels of the table and the outer field tests. -/
private def joined {J : Type} (X : Key J → RealTest) : Key (J ⊕ L) → RealTest
  | .inl (.inl i,b,j) => X (.inl (i,b,j))
  | .inl (.inr l,_,_) => g l
  | .inr j => X (.inr j)

omit [Fintype L] in
private theorem joined_restrict {J : Type} (X : Key J → RealTest) (ω : Field 2) :
    restrict Sum.inl (Limit.vector Limit.color (joined g X) ω) = Limit.vector Limit.color X ω := by
  funext y
  rcases y with ⟨i,b,j⟩ | j <;> rfl

/-- One centred table reading against a moderate function of the field. -/
theorem weak_table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    (he : Vanishing e) (hn : ∀ᶠ j in atTop, 4 ≤ ℓ j)
    (hℓ : ∀ᶠ j in atTop, (e j).val * ℓ j = a.val)
    (hc : Tendsto (fun j => Report.Mesh.conversion ν z (e j) (ℓ j)) atTop (𝓝 c))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M) {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun j => position (e j) (v j)) atTop (𝓝 x))
    (t : Grid.Net.Public H) (w : Weight (Grid.Net.Index k M))
    (hgc : ∀ l, HasCompactSupport ⇑(g l)) {h : (L → ℝ) → ℝ} (hh : Moderate h) :
    let U := Sensor.table (Limit.window W c) H k hk M 3 a x t
    Tendsto (fun j => ∫ σ, Grid.centered ν (Response.Root.root ν M w (Grid.Net.table W ν H k (ℓ j) M t))
        (shiftSpin (v j) σ) * h (values col g ((z (e j)).val • S (e j) σ)) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, (U.rootRead μ M w ω - ∫ τ, U.rootRead μ M w τ ∂μ.toMeasure) * h (values col g ω)
        ∂μ.toMeasure)) := by
  intro U
  let T := fun j => Grid.Net.table W ν H k (ℓ j) M t
  let X := fun j => Report.Mesh.cellTests W H k hk M a t Report.Mesh.empty ν z (e j) (ℓ j) (v j)
  let Y := Limit.tests W H k hk M 3 a t Report.Mesh.empty c x
  have hc₃ : Tendsto (fun j => Report.Mesh.conversion ν z (e j) (ℓ j)) atTop
      (𝓝 (c * a.val^((3:ℝ)-3))) := by simpa using hc
  have hm : ∀ y, Motion (fun j => joined g (X j) y) (joined g Y y) := by
    rintro (⟨i | l,b,d⟩ | j)
    · exact Report.Mesh.tests_motion W H k hk a t Report.Mesh.empty he hℓ hc₃ hv (.inl (i,b,d))
    · exact still (hgc l)
    · exact Report.Mesh.tests_motion (M := M) W H k hk a t Report.Mesh.empty he hℓ hc₃ hv (.inr j)
  let p := fun j => Limit.project (law ν S z (e j)) Limit.color (joined g (X j))
  let q := Limit.project μ Limit.color (joined g Y)
  have hj : Limit.Joint p q := Limit.joint (fun j => FirstZero.law_regular hν hS z (e j)) hl Limit.color hm
  obtain ⟨r,B,hr,hB,_,hcont⟩ := hj.bounded
  obtain ⟨P,r',B',hP,hPq,hPp⟩ := hj.path
  let F (ρ : ProbabilityMeasure (Data (Grid.Net.Index k M ⊕ L))) (y : Data (Grid.Net.Index k M ⊕ L)) :=
    Report.root ρ Sum.inl U.layout M w y
  let k' (y : Data (Grid.Net.Index k M ⊕ L)) := h fun l => y (.inl (.inr l,none,col l))
  have ht := hP.tendsto_integral ((hP.centered (Report.root_tame hP Sum.inl U.layout M w)).mul
    (hh.tame (fun l => .inl (.inr l,none,col l)) fun _ => hP.tame _))
  rw [hPq] at ht
  have hrest (ρ : ProbabilityMeasure (Data (Grid.Net.Index k M ⊕ L))) :
      MeasurePreserving (restrict Sum.inl) ρ.toMeasure (ρ.map (restrict (Sum.inl : Grid.Net.Index k M → _))).toMeasure :=
    ⟨measurable_restrict _,rfl⟩
  have hFm (ρ : ProbabilityMeasure (Data (Grid.Net.Index k M ⊕ L))) : Measurable (F ρ) := by
    have h₁ : F ρ = Limit.root (ρ.map (restrict (Sum.inl : Grid.Net.Index k M → _))) U.layout M w ∘ restrict Sum.inl :=
      funext (root_restrict (hrest ρ) U.layout M w)
    rw [h₁]
    exact (Limit.measurable_root _ _ _ _).comp (measurable_restrict _)
  have hkm : Measurable k' := hh.1.measurable.comp (Measurable.of_eval fun l => measurable_pi_apply _)
  -- the limit side
  have hq := Limit.project_preserving μ Limit.color (joined g Y)
  have hroot (ω : Field 2) : F q (Limit.vector Limit.color (joined g Y) ω) = U.rootRead μ M w ω := by
    have h₁ := (hrest q).comp hq
    have h₂ : restrict Sum.inl ∘ Limit.vector Limit.color (joined g Y) = Limit.field U Report.Mesh.empty := by
      rw [show restrict Sum.inl ∘ Limit.vector Limit.color (joined g Y) = Limit.vector Limit.color Y from
        funext (joined_restrict g Y),Limit.tests_eq]
    rw [h₂] at h₁
    change Report.root q Sum.inl U.layout M w _ = _
    rw [root_restrict (hrest q)]
    change Limit.root _ U.layout M w ((restrict Sum.inl ∘ Limit.vector Limit.color (joined g Y)) ω) = _
    rw [h₂,Limit.root_field h₁]
  have hlim : (∫ y, (F q y - ∫ y', F q y' ∂q.toMeasure) * k' y ∂q.toMeasure) =
      ∫ ω, (U.rootRead μ M w ω - ∫ τ, U.rootRead μ M w τ ∂μ.toMeasure) * h (values col g ω) ∂μ.toMeasure := by
    rw [Limit.integral_of_preserving hq (F := fun y => (F q y - ∫ y', F q y' ∂q.toMeasure) * k' y)
      (((hFm q).sub measurable_const).mul hkm),Limit.integral_of_preserving hq (hFm q)]
    simp only [hroot]
    rfl
  rw [← hlim]
  refine ht.congr' ?_
  filter_upwards [hPp,hn,hℓ,hcont] with j h₁ h₂ h₃ h₄
  rw [h₁]
  -- the lattice side
  have hs : MeasurePreserving (fun σ => (z (e j)).val • S (e j) σ) ν.toMeasure (law ν S z (e j)).toMeasure :=
    ⟨(lattice_scaled hS z _).1,rfl⟩
  have hp := (Limit.project_preserving (law ν S z (e j)) Limit.color (joined g (X j))).comp hs
  have hspin : restrict Sum.inl ∘ (Limit.vector Limit.color (joined g (X j)) ∘ fun σ => (z (e j)).val • S (e j) σ) =
      Limit.spin (T j) z (e j) Report.Mesh.empty (v j) := by
    funext σ
    change restrict Sum.inl (Limit.vector Limit.color (joined g (X j)) ((z (e j)).val • S (e j) σ)) = _
    rw [joined_restrict]
    exact Report.Mesh.cellTests_eq W H k hk a t Report.Mesh.empty hS hg hM h₂ h₃ (v j) σ
  have hp' := (hrest (p j)).comp hp
  rw [hspin] at hp'
  have hroot' (σ : SpinConfiguration 2) :
      F (p j) (Limit.vector Limit.color (joined g (X j)) ((z (e j)).val • S (e j) σ)) =
        Response.Root.root ν M w (T j) (shiftSpin (v j) σ) := by
    change Report.root (p j) Sum.inl U.layout M w _ = _
    rw [root_restrict (hrest (p j))]
    change Limit.root _ (T j) M w ((restrict Sum.inl ∘
      (Limit.vector Limit.color (joined g (X j)) ∘ fun σ => (z (e j)).val • S (e j) σ)) σ) = _
    rw [hspin]
    exact Limit.root_spin hν hp' hr hB (controlled_restrict (hrest (p j)) h₄) M w σ
  have hmean : (∫ y, F (p j) y ∂(p j).toMeasure) = ∫ σ, Response.Root.root ν M w (T j) σ ∂ν.toMeasure := by
    rw [Limit.integral_of_preserving ((hp.comp ((Threshold.reflected hν).1.stationary (-(v j))))) (hFm (p j))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change F (p j) (Limit.vector Limit.color (joined g (X j)) ((z (e j)).val • S (e j) (shiftSpin (-(v j)) σ))) = _
    rw [hroot']
    congr 1
    funext y
    simp only [shiftSpin,← add_assoc,neg_add_cancel,zero_add]
  rw [Limit.integral_of_preserving hp (F := fun y => (F (p j) y - ∫ y', F (p j) y' ∂(p j).toMeasure) * k' y)
    (((hFm (p j)).sub measurable_const).mul hkm),hmean]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (F (p j) (Limit.vector Limit.color (joined g (X j)) ((z (e j)).val • S (e j) σ)) - _) * _ = _
  rw [hroot']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
