module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Value

/-! Reordering the finite list and translating every site by the same
lattice displacement preserve the actual joint reading. These exact
identities pass through the rounded-grid limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)

def permute {E : Type*} (σ : Equiv.Perm (Fin q)) (x : Axis q → E) : Axis q → E :=
  fun i => x (σ i.1, i.2)

private theorem indices_perm (σ : Equiv.Perm (Fin q)) :
    ((Product.indices q).map σ).Perm (Product.indices q) := by
  have hu (i : Fin q) : i ∈ Product.indices q := by simp [Product.indices]
  refine (List.perm_ext_iff_of_nodup (Product.indices_nodup.map σ.injective)
    Product.indices_nodup).mpr fun i => ⟨fun _ => hu i, fun _ => ?_⟩
  exact List.mem_map.mpr ⟨σ.symm i,hu _,σ.apply_symm_apply i⟩

private theorem grouped_perm {J K : List (Fin q)} (h : J.Perm K)
    (f : Fin q → Test) (x : Fin q → Site) :
    Product.groupedSeries s J f x = Product.groupedSeries s K f x := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [Product.groupedSeries_cons, Product.groupedSeries_cons, ih]
  | swap i j J =>
    simp only [Product.groupedSeries_cons, ← blend_assoc]
    congr 1
    exact blend_comm _ _
  | trans _ _ hl hr => exact hl.trans hr

private theorem grouped_reindex (J : List (Fin q)) (σ : Equiv.Perm (Fin q))
    (f : Fin q → Test) (x : Fin q → Site) :
    Product.groupedSeries s (J.map σ) f x = Product.groupedSeries s J (f ∘ σ) (x ∘ σ) := by
  rw [Product.groupedSeries, Product.groupedSeries, List.map_map]
  rfl

theorem separated_permute (σ : Equiv.Perm (Fin q)) {x : Region q} (hx : x ∈ separated q) :
    permute σ x ∈ separated q := by
  change Function.Injective (positions x ∘ σ)
  exact hx.comp σ.injective

def translate (u : Site) (x : Region q) : Region q := fun i => (u i.2:ℝ)+x i

theorem separated_translate (u : Site) {x : Region q} (hx : x ∈ separated q) :
    translate u x ∈ separated q := by
  intro i j h
  apply hx
  funext k
  exact add_left_cancel (congrFun h k)

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M

theorem gridRead_permute (L : Dual ℝ B) (P : Fin q → Label s) (σ : Equiv.Perm (Fin q))
    (n : ℕ) (x : Mesh q) :
    gridRead a M L (P ∘ σ) n (permute σ x) = gridRead a M L P n x := by
  unfold gridRead Product.joint Product.observation
  change L (a.eval M (Letter.Center.reading s.dynamics.Q
    (Product.groupedSeries s (Product.indices q) (batch P n ∘ σ) (sites x ∘ σ)))) = _
  rw [← grouped_reindex, grouped_perm (indices_perm σ)]

theorem kernel_permute (h : Available s) (P : Fin q → Label s) (σ : Equiv.Perm (Fin q))
    {x : Region q} (hx : x ∈ separated q) :
    kernel a M (P ∘ σ) (permute σ x) = kernel a M P x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, sub_eq_zero]
  apply tendsto_nhds_unique (kernel_tendsto a M h (P ∘ σ) L (separated_permute σ hx))
  have hs (n : ℕ) : Grid.snap (width m) n (permute σ x) =
      permute σ (Grid.snap (width m) n x) := rfl
  exact (kernel_tendsto a M h P L hx).congr fun n => by rw [hs, gridRead_permute]

theorem gridRead_translate (L : Dual ℝ B) (P : Fin q → Label s) (n : ℕ) (u : Site) (x : Mesh q) :
    gridRead a M L P n (fun i => u i.2 + x i) = gridRead a M L P n x := by
  unfold gridRead Product.joint Product.observation
  change L (a.eval M (Letter.Center.reading s.dynamics.Q
    (Product.groupedSeries s (Product.indices q) (batch P n) (fun i => u + sites x i)))) = _
  rw [← Product.groupedSeries_shift, reading_translate]

private theorem snap_translate (c : Site) (x : Region q) (n : ℕ) :
    Grid.snap (width m) n (translate c x) =
      fun i => ((width m)^n • c) i.2 + Grid.snap (width m) n x i := by
  funext i
  simp only [Grid.snap, translate, mul_add, Pi.smul_apply, nsmul_eq_mul]
  have h : ((width m:ℝ)^n) * (c i.2:ℝ) = (((↑((width m)^n):ℤ) * c i.2 : ℤ):ℝ) := by
    push_cast
    rfl
  rw [h, add_comm (((↑((width m)^n):ℤ) * c i.2 : ℤ):ℝ), Int.floor_add_intCast, add_comm]

theorem kernel_translate (h : Available s) (P : Fin q → Label s) (c : Site)
    {x : Region q} (hx : x ∈ separated q) :
    kernel a M P (translate c x) = kernel a M P x := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, sub_eq_zero]
  apply tendsto_nhds_unique (kernel_tendsto a M h P L (separated_translate c hx))
  exact (kernel_tendsto a M h P L hx).congr fun n => by
    rw [snap_translate, gridRead_translate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
