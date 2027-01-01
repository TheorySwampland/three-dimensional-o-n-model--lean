module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Apart

/-! Localize a class by exhibiting one normal representative on its physical
support. Products of separated classes are supported on the union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

variable {r : ℝ} {P Q : Graph → Prop} {x y : Space M r}

def Localized (M : Model F) (r : ℝ) (P : Graph → Prop) (x : Space M r) :=
  ∃ v, Carried P v ∧ project M r v = x

theorem Localized.zero (M : Model F) (r : ℝ) (P : Graph → Prop) : Localized M r P 0 :=
  ⟨0,Carried.zero _,map_zero _⟩

theorem Localized.unit (M : Model F) (r : ℝ) (h : P vacuum) : Localized M r P 1 :=
  ⟨M.raw r vacuum,Carried.raw M r h,project_unit M r⟩

theorem Localized.add (hx : Localized M r P x) (hy : Localized M r P y) :
    Localized M r P (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,hu.add hv,map_add _ _ _⟩

theorem Localized.smul (hx : Localized M r P x) (a : ℝ) :
    Localized M r P (a • x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨_,hu.smul a,map_smul _ _ _⟩

theorem Localized.mono (hx : Localized M r P x) (h : ∀ g, P g → Q g) :
    Localized M r Q x := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨_,hu.mono h,rfl⟩

theorem Carried.localized {v : N Graph} (h : Carried P v) (M : Model F) (hs : 0 < s) (r : ℝ) :
    Localized M r P (lift M hs r v) :=
  ⟨_,h.reprice M hs r,rfl⟩

variable {I J : Type} {u : I → Atlas.Space} {t : J → Finset I} {y₀ : Finset I}

theorem localized_product (A : J → Space M r) (v : Finset J)
    (h : ∀ j ∈ v, Localized M r (M.Valid u s (t j)) (A j))
    (ha : M.Apart u s (fun j : v => t j.val)) (hy : ∀ j ∈ v, t j ⊆ y₀) :
    Localized M r (M.Valid u s y₀) (∏ j ∈ v, A j) := by
  rcases v.eq_empty_or_nonempty with he|hn
  · rw [he,prod_empty]
    exact Localized.unit M r (M.vacuum_valid u s y₀)
  let : Nonempty ↥v := hn.to_subtype
  choose x hx hp using fun j : v => h j.val j.property
  refine ⟨M.collect r ↥v x,
    Carried.collect M r hx (fun _ hg => Model.combine hg ha (fun j => hy _ j.property)),?_⟩
  rw [project_collect,← prod_coe_sort v A]
  exact prod_congr rfl fun j _ => hp j

theorem tested_right (M : Model F) (r : ℝ) (T : Table.Map Graph) (ht : Symmetric M r T)
    (x : Space M r) : Tested (fun w => read M r T ht (x * project M r w)) := by
  obtain ⟨v,rfl⟩ := surjective M r x
  exact combine_right M r v T

theorem Localized.exchange {z : Space M r} (hz : Localized M r P z)
    (T : Table.Map Graph) (ht : Symmetric M r T)
    (h : ∀ g, P g → read M r T ht (x * project M r (M.raw r g)) =
      read M r T ht (y * project M r (M.raw r g))) :
    read M r T ht (x * z) = read M r T ht (y * z) := by
  obtain ⟨v,hv,rfl⟩ := hz
  exact hv.exchange M r (tested_right M r T ht x) (tested_right M r T ht y) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
