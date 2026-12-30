module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Algebra
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Reach

/-! A uniform local price supplies representatives on every larger
free graph with the same field. It can thus be used on either side
of a separating annulus. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open Stress.Fixed

structure Paid (I : Finset Site) (a : Site → ℝ) (X : Observable) (M : ℝ) : Prop where
  charge : ∀ {Ω D : Finset Site}, I ⊆ D → D ⊆ Ω → Charged Ω D I a X M

namespace Paid

variable {I J : Finset Site} {a : Site → ℝ} {X Y Z : Observable} {M N : ℝ}

theorem here (h : Paid I a X M) : Charged I I I a X M :=
  h.charge (Finset.Subset.refl _) (Finset.Subset.refl _)

theorem nonneg (h : Paid I a X M) : 0 ≤ M := h.here.nonneg

theorem bounded (h : Paid I a X M) : IsBoundedObservable X := h.here.bounded

theorem support (h : Paid I a X M) : DependsOn X (I : Set Site) := h.here.support

theorem direct (hx : IsBoundedObservable X) (hs : DependsOn X (I : Set Site))
    (hm : ∀ D, I ⊆ D → mean D a (fun σ => |X σ|) ≤ M) : Paid I a X M :=
  ⟨fun h _ => Charged.direct hx hs (hm _ h)⟩

theorem zero (I : Finset Site) (a : Site → ℝ) : Paid I a 0 0 := by
  apply direct (.of_continuous continuous_const) (fun _ _ _ => rfl)
  intro D _
  change mean D a (fun _ => |(0:ℝ)|) ≤ 0
  simp only [mean_eq,abs_zero,zero_mul,MeasureTheory.integral_zero,zero_div,le_refl]

theorem mono (h : Paid I a X M) (hm : M ≤ N) : Paid I a X N :=
  ⟨fun hi hd => (h.charge hi hd).mono hm⟩

theorem extend (h : Paid I a X M) (hj : I ⊆ J) : Paid J a X M :=
  ⟨fun hi hd => Shield.enlarge (h.charge (hj.trans hi) hd) hj⟩

theorem smul (h : Paid I a X M) (r : ℝ) : Paid I a (r • X) (|r| * M) :=
  ⟨fun hi hd => (h.charge hi hd).smul r⟩

theorem add (h : Paid I a X M) (k : Paid I a Y N) : Paid I a (X+Y) (M+N) :=
  ⟨fun hi hd => (h.charge hi hd).add (k.charge hi hd)⟩

theorem neg (h : Paid I a X M) : Paid I a (-X) M := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using h.smul (-1)

theorem sub (h : Paid I a X M) (k : Paid I a Y N) : Paid I a (X-Y) (M+N) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem symm (h : Paid I a (X-Y) M) : Paid I a (Y-X) M := by
  simpa only [neg_sub] using h.neg

theorem trans (h : Paid I a (X-Y) M) (k : Paid I a (Y-Z) N) : Paid I a (X-Z) (M+N) := by
  simpa only [sub_add_sub_cancel] using h.add k

theorem apply (h : Paid I a (X-Y) M) (k : Paid I a Y N) : Paid I a X (M+N) := by
  simpa only [sub_add_cancel] using h.add k

end Paid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
