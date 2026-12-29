module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth

/-! For fixed signs, moving the locations inside the configuration
space moves a word continuously in norm. The same holds after an
insertion of these points into a fixed incoming word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {X : Type*} {l : Filter X} {z : Config 2 n} {w : X → Config 2 n}

theorem mass_limit (ht : Tendsto w l (𝓝 z)) (hz : Good z) (Δ : ℝ) (i : Fin n) :
    Tendsto (fun x => mass Δ (w x i)) l (𝓝 (mass Δ (z i))) :=
  ((continuous_radius.tendsto _).comp (tendsto_pi_nhds.mp ht i)).rpow_const
    (Or.inl (radius_pos (hz.2.1 i)).ne')

theorem value_limit (g : Geometry K Δ) (q : Fin n → Bool)
    (hw : ∀ x, Good (w x)) (hz : Good z) (ht : Tendsto w l (𝓝 z)) :
    Tendsto (fun x => (Sheet.mk n q (w x) (hw x)).value K Δ) l
      (𝓝 ((Sheet.mk n q z hz).value K Δ)) := by
  simp only [Sheet.value_eq,Sheet.mass,cosine]
  refine (tendsto_finsetProd Finset.univ fun i _ => mass_limit ht hz Δ i).smul ?_
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  exact tendsto_const_nhds.smul
    ((state_smooth g.conformal j hz).continuousAt.tendsto.comp ht)

theorem push_limit (g : Geometry K Δ) (q : Fin n → Bool)
    (hw : ∀ x, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z)) (a : Sheet) :
    Tendsto (fun x => (((hw x).slice q).push a).value K Δ) l
      (𝓝 (((hz.slice q).push a).value K Δ)) := by
  have ha : Tendsto (fun x => Fin.append (w x) (s • a.z)) l
      (𝓝 (Fin.append z (s • a.z))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact tendsto_pi_nhds.mp ht i
    | right i =>
      simp only [Fin.append_right]
      exact tendsto_const_nhds
  exact value_limit g (Fin.append q a.q) (fun x => ((hw x).slice q).push_good a)
    ((hz.slice q).push_good a) ha

theorem act_limit (g : Geometry K Δ) (q : Fin n → Bool)
    (hw : ∀ x, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z))
    (A : ∀ x, Action K Δ ((hw x).slice q)) (B : Action K Δ (hz.slice q)) (a : Sheet) :
    Tendsto (fun x => (A x).map (a.value K Δ)) l (𝓝 (B.map (a.value K Δ))) := by
  simp only [fun x => (A x).acts a,B.acts a]
  exact tendsto_const_nhds.smul
    ((push_limit g q hw hz ht a).add (push_limit g q hw hz ht a.conjugate))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
