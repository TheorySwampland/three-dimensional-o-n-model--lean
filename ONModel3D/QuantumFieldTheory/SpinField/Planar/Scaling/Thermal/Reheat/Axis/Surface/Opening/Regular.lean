module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Result

/-! Box transport identifies the common plane, all separated planar
patches and the local vectors obtained by shrinking these patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery Recovery.Plane
open Recovery.Plane.Transport
open Recovery.Plane.Footprint (planeLift small J_le)
open Recovery.Plane.Local (rectangle neighborhood)
open Recovery.Strong.Magnetic (info info_mono)
open Recovery.Plane.Contact (compact_rectangle)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono lpMeas_iInf)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Separation.Boundary (Markov)
open Set
open scoped RealInnerProductSpace
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ)

include r hS h

theorem box {D : Set (Point 2)} (hd : Recovery.Block.Unit.Rectangular D) :
    Opening.Transports ρ b μ π G
      (fun n => Cell.information (location (a n) ⁻¹' D)) (info D) := by
  simpa only [iSup_const,Set.iUnion_const] using
    boxes r hS h (D := fun _ : Unit => D) (fun _ => hd)
      (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))

theorem plane (hc : Guard.Corner) : Opening.Transports ρ b μ π G (fun _ => face) zeroRecord :=
  plane_of_box r hS h hc (fun hd => Opening.box r hS h hd)

omit r in
theorem markov (hc : Guard.Corner) :
    Markov μ.toMeasure (info future) (info past) zeroRecord := by
  obtain ⟨ρ,hρ,π,G,r⟩ := Surface.exists_realization hS h
  let _ : IsProbabilityMeasure ρ := hρ
  exact markov_of_plane r hS h (plane r hS h hc)

theorem rectangle_limit {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {e : ι → ℝ} {A : ι → Set Site}
    (hk : Tendsto k l atTop) (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ rectangle u v,
      dist (location (a (k i)) x) (planeLift y) ≤ e i)
    {C : ℝ} {f : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ.toMeasure}
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in l, f i ∈ lpMeas ℝ ℝ ((Cell.information (A i)).comap (π (k i))) 2 ρ)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => ⟪embed r.field x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' rectangle u v)) 2 μ.toMeasure := by
  rw [Local.germ_eq hre him]
  exact Opening.localize r (A := fun i => Cell.information (A i))
    (fun j => Opening.box r hS h (Local.neighborhood_rectangular hre him j))
    (fun _ _ h => info_mono (Local.neighborhood_antitone u v h))
    hk (Local.eventually_information (a := fun i => a (k i)) hre him he hA) hb hf hw

theorem rectangles_limit {I : Type} [Fintype I] {u v : I → ℂ}
    (hre : ∀ b, (u b).re ≤ (v b).re) (him : ∀ b, (u b).im ≤ (v b).im)
    (hd : Pairwise fun b c => Disjoint (rectangle (u b) (v b)) (rectangle (u c) (v c)))
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {e : ι → ℝ} {A : ι → Set Site}
    (hk : Tendsto k l atTop) (he : Tendsto e l (𝓝 0))
    (hA : ∀ᶠ i in l, ∀ x ∈ A i, ∃ y ∈ Local.Union.patch u v,
      dist (location (a (k i)) x) (planeLift y) ≤ e i)
    {C : ℝ} {f : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ.toMeasure}
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in l, f i ∈ lpMeas ℝ ℝ ((Cell.information (A i)).comap (π (k i))) 2 ρ)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => ⟪embed r.field x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.Union.patch u v)) 2 μ.toMeasure := by
  obtain ⟨n₀,hsep⟩ := Local.Union.exists_disjoint hre him hd
  rw [Local.Union.germ_eq hre him n₀]
  exact Opening.localize r (A := fun i => Cell.information (A i))
    (fun j => boxes r hS h (D := fun b => neighborhood (u b) (v b) (j+n₀))
      (fun b => Local.neighborhood_rectangular (hre b) (him b) (j+n₀)) (hsep j))
    (Local.Union.info_antitone u v n₀) hk
    (fun j => Local.Union.eventually_information (a := fun i => a (k i)) hre him he hA (j+n₀)) hb hf hw

variable {V E : Set ℂ} {δ : ℝ} {y : Lp ℝ 2 μ.toMeasure}

theorem pieces_small (hy : y ∈ pieces r V δ) :
    y ∈ lpMeas ℝ ℝ (small μ V δ) 2 μ.toMeasure := by
  classical
  obtain ⟨I,hI,u,v,hre,him,hd,hV,hδ,l,hl',hk,e,A,C,f,he,hA,hb,hf,hw⟩ := hy
  let _ : Finite I := hI
  let _ : Fintype I := Fintype.ofFinite I
  let _ : l.NeBot := hl'
  exact Opening.Joint.separate_reading r hS h.fine hre him hd (Footprint.small_le μ V δ)
    (fun i => Footprint.patch_le_small (compact_rectangle _ _) (hV i) (hδ i))
    (rectangles_limit r hS h hre him hd
      (k := id) (tendsto_id.mono_left hk) he hA hb hf hw)

theorem pieces_footprint (hv : IsOpen V) (hc : IsCompact (closure V))
    (he : closure V ⊆ E) (hy : ∀ δ > 0, y ∈ closure (pieces r V δ)) :
    y ∈ lpMeas ℝ ℝ (Footprint.J μ E) 2 μ.toMeasure := by
  apply lpMeas_mono _ (Footprint.J0_le_J hv hc he)
  have hm : Antitone fun n => small μ V (Local.width n) :=
    fun _ _ h => Footprint.small_mono Subset.rfl (Local.width_antitone h)
  rw [Footprint.J0_eq_iInf μ V Local.width_pos Local.width_tendsto,
    lpMeas_iInf _ (fun _ => Footprint.small_le _ _ _) hm,Submodule.mem_iInf]
  intro n
  have hs : IsClosed (lpMeas ℝ ℝ (small μ V (Local.width n)) 2 μ.toMeasure :
      Set (Lp ℝ 2 μ.toMeasure)) := isClosed_aestronglyMeasurable (Footprint.small_le _ _ _)
  exact closure_minimal (fun _ hi => pieces_small r hS h hi) hs (hy _ (Local.width_pos n))

theorem inside_le (E : Set ℂ) :
    closure (inside r E) ⊆ (Recovery.Plane.Transport.record μ.toMeasure (J_le μ E) : Set (Lp ℝ 2 μ.toMeasure)) := by
  apply closure_minimal _ (isClosed_aestronglyMeasurable (J_le μ E))
  rintro _ ⟨V,hv,hc,he,hy⟩
  exact pieces_footprint r hS h hv hc he hy


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
